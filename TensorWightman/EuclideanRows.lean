module

public import TensorWightman.EuclideanComparison

@[expose] public section

/-!
# From rational reflection rows to real vacuum words and back

Equality of a row at fixed component labels is equivalent to
equality of the corresponding real smeared products. The row
vectors may belong to different Hilbert spaces.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Tube Multi JointVacuum EuclideanStates
open ComponentData (Kernels WightmanAxioms RationalPoints embed sample_sequence ComponentList)
open Fields (Index basis)
open TensorLabels (component)
open Corr (SpaceTest)

variable {n : ℕ} {Tag : Type} {r : Tag → ℕ} {D B : Kernels r}

namespace Wightman.System
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E} {W : System d L}
  {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {b : Last.Data G} {Z : System b L}

theorem points_of_letters (i : Fin n → L) (c : Fin n → ℂ) (v : E) (w : G)
    (he : ∀ f : Fin n → SpaceTest,
      ⟪v,(W.letters i f : E)⟫_ℂ = ⟪w,(Z.letters i f : G)⟫_ℂ)
    (y : Points n) :
    ⟪v,W.point (fun j => c j • i j) y⟫_ℂ =
      ⟪w,Z.point (fun j => c j • i j) y⟫_ℂ := by
  let a := fun j => c j • i j
  have h : (Cone.scalar (W.distribution a) v).comp (flip n) =
      (Cone.scalar (Z.distribution a) w).comp (flip n) := by
    apply ContinuousLinearMap.ext_on (Lists.elem_dense n)
    rintro _ ⟨f,rfl⟩
    change ⟪v,W.distribution a (flip n (Lists.elementary f))⟫_ℂ =
      ⟪w,Z.distribution a (flip n (Lists.elementary f))⟫_ℂ
    rw [W.on_products,Z.on_products,letters_scaled,letters_scaled,Submodule.coe_smul_of_tower,
      Submodule.coe_smul_of_tower,inner_smul_right,inner_smul_right,he]
  have ht := DFunLike.congr_fun h (flip n (Residual.packet (Cone.cone n) (Cone.exponent n y)))
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,flip_flip] at ht
  exact ht

end Wightman.System

namespace ComponentData.WightmanAxioms
open Wightman.Multiplet
variable (h : WightmanAxioms D) (k : WightmanAxioms B)

theorem row_iff (V : Windows (Index r)) (i : Fin n → Index r)
    (v : h.reconstruct.Space) (w : k.reconstruct.Space) :
    (∀ q : RationalPoints n, ∀ hq : embed q ∈ (V i).region,
      ⟪v,h.osVector (configuration (V := V) ⟨n,i,q,hq⟩)⟫_ℂ =
      ⟪w,k.osVector (configuration (V := V) ⟨n,i,q,hq⟩)⟫_ℂ) ↔
    ∀ f : Fin n → SpaceTest,
      ⟪v,h.reconstruct.ket (wordAt (component ∘ i) f)⟫_ℂ =
      ⟪w,k.reconstruct.ket (wordAt (component ∘ i) f)⟫_ℂ := by
  refine ⟨h.compare_row k V i v w,fun he q hq => ?_⟩
  rw [h.os_point,k.os_point]
  apply Wightman.System.points_of_letters (W := h.reconstruct.fields.system)
    (Z := k.reconstruct.fields.system) (component ∘ i)
    (fun j => Wightman.Multiplet.phase (i j)) v w
  intro f
  simp only [Wightman.System.letters,Wightman.FieldsOn.same_words]
  exact he f

def wordVector (l : ComponentList r) := h.reconstruct.ket (liftList l)

lemma wordVector_at (i : Fin n → Index r) (f : Fin n → SpaceTest) :
    h.wordVector (wordAt i f) = h.reconstruct.ket (wordAt (component ∘ i) f) := by
  rw [wordVector,OperatorTheory.lift_at]

lemma word_inner (l m : ComponentList r) :
    ⟪h.wordVector l,h.wordVector m⟫_ℂ = read D (adjointList l ++ m) := by
  have he := (OperatorTheory.onCore_matches h.represents).gram l m
  rw [OperatorTheory.onCore_ket,OperatorTheory.onCore_ket] at he
  exact he

def GramThrough (h : WightmanAxioms D) (k : WightmanAxioms B)
    (V : Windows (Index r)) (d : ℕ) : Prop :=
  ∀ s t : Sample V, s.1 ≤ d → t.1 ≤ d → (h.sampled V).gram s t = (k.sampled V).gram s t

theorem rows_iff (V : Windows (Index r)) (d : ℕ)
    (v : h.reconstruct.Space) (w : k.reconstruct.Space) :
    (∀ s : Sample V, s.1 ≤ d →
      ⟪v,h.osVector (configuration s)⟫_ℂ = ⟪w,k.osVector (configuration s)⟫_ℂ) ↔
    ∀ l : ComponentList r, l.length ≤ d → ⟪v,h.wordVector l⟫_ℂ = ⟪w,k.wordVector l⟫_ℂ := by
  constructor
  · intro he l hl
    have hh := (h.row_iff k V (Prod.fst ∘ l.get) v w).mp
      (fun q hq => he ⟨l.length,_,q,hq⟩ hl) (Prod.snd ∘ l.get)
    rw [← h.wordVector_at,← k.wordVector_at,elementary_at] at hh
    exact hh
  rintro he ⟨n,i,q,hq⟩ hn
  refine (h.row_iff k V i v w).mpr (fun f => ?_) q hq
  rw [← h.wordVector_at,← k.wordVector_at]
  exact he _ (by rw [wordAt,List.length_ofFn]; exact hn)

end ComponentData.WightmanAxioms
end TensorWightman.QFT
