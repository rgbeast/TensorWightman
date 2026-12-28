module

public import TensorWightman.LocalSamples
public import TensorWightman.OperatorUniqueness
public import TensorWightman.RationalDetermination

@[expose] public section

/-!
# How much local input fixes a tensor Wightman theory?

Each individual correlation is determined by a countable set of
normalized local products in an arbitrary nonempty open subset of its
real configuration space. Each order and index tuple can use a different
region. The comparison is between admissible data and is exact.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Reconstruction JointVacuum
open Corr (SpaceTest)
open Fields (Index)
open ComponentData (Kernels WightmanAxioms)
open TensorLabels (Space component)

variable {Tag A : Type} {r : Tag → ℕ} {s : A → ℕ}
  {D B : Kernels r} {C : Kernels s} {n : ℕ} {U : Set (Positions n)} {N : ℕ}

namespace ComponentData

/-- A different open window and a different scale cutoff are allowed for
each individual distribution. -/
def SameLocal (D B : Kernels r) : Prop :=
  ∀ {n : ℕ} (i : Fin n → Index r), ∃ (U : Set (Positions n)) (N : ℕ),
    IsOpen U ∧ U.Nonempty ∧ ∀ F ∈ localTests U N, D i F = B i F

namespace WightmanAxioms
variable (h : WightmanAxioms D)

include h in
theorem suffix (i : Fin n → Index r) : HasSuffixBoundary (D i) := by
  let hm := h.represents.realizes h
  refine ⟨Space r,_,component ∘ i,Reeh.SuffixBoundary.of_model hm,?_⟩
  intro f
  rw [Distributions.on_product,Data.recovers]
  rfl

include h in
theorem local_component (k : WightmanAxioms C) (i : Fin n → Index r) (j : Fin n → Index s)
    (hu : IsOpen U) (hne : U.Nonempty) :
    (∀ F ∈ localTests U N, D i F = C j F) ↔ D i = C j :=
  ⟨(h.suffix i).determine (k.suffix j) hu hne,fun he _ _ => by rw [he]⟩

include h in
theorem full_support (i : Fin n → Index r) (hi : D i ≠ 0) (hu : IsOpen U) (hne : U.Nonempty)
    (N : ℕ) : ∃ F ∈ localTests U N, D i F ≠ 0 :=
  ((h.suffix i).nonzero_iff hu hne N).mp hi

include h in
theorem local_relation {I : Type} [Fintype I] (i : I → Fin n → Index r) (c : I → ℂ)
    (hu : IsOpen U) (hne : U.Nonempty) (he : ∀ F ∈ localTests U N, ∑ k, c k * D (i k) F = 0) :
    ∀ F, ∑ k, c k * D (i k) F = 0 := by
  let T := ∑ k, c k • D (i k)
  have ht : HasSuffixBoundary T := HasSuffixBoundary.sum (fun k => (h.suffix (i k)).smul (c k))
  have hh (F : JointTest n) : T F = ∑ k, c k * D (i k) F := by
    simp only [T,sum_apply,smul_apply,smul_eq_mul]
  have hz := ht.vanish (N := N) hu hne (fun F hf => (hh F).trans (he F hf))
  intro F
  rw [← hh,hz]
  rfl

variable (k : WightmanAxioms B)
include h k

theorem local_iff : SameLocal D B ↔ @D = @B := by
  constructor
  · intro hDB
    funext m i
    obtain ⟨V,M,hv,hn,he⟩ := hDB i
    exact (h.local_component k i i hv hn (N := M)).mp he
  intro he
  subst B
  exact fun _ => ⟨univ,0,isOpen_univ,univ_nonempty,fun _ _ => rfl⟩

theorem local_iff_euclidean : SameLocal D B ↔ h.SameSamples k :=
  (h.local_iff k).trans (h.samples_iff k).symm

theorem unitary_of_local (he : SameLocal D B)
    {M N : Model (Space r)} (hm : Represents D M) (hn : Represents B N) :
    ∃! U : M.Space ≃ₗᵢ[ℂ] N.Space, Model.Intertwines (M := M) (N := N) U := by
  have ht := (h.local_iff k).mp he
  subst B
  exact hm.unique_unitary hn

end WightmanAxioms
end ComponentData

namespace OperatorTheory.System
variable {X Y : System r}

/-- Test agreement in any local laboratory on operator products. -/
def LocalAgreement (X Y : System r) (V : Set H4) (N : ℕ) : Prop :=
  ∀ {n : ℕ} (i : Fin n → Index r) (f : Fin n → SpaceTest),
    (∀ k, f k ∈ Reeh.smears V N) →
      X.expectation (wordAt i f) = Y.expectation (wordAt i f)

theorem local_iff_unitary {V : Set H4} (hv : IsOpen V) (hne : V.Nonempty) (N : ℕ) :
    LocalAgreement X Y V N ↔ ∃! U : X.E ≃ₗᵢ[ℂ] Y.E, X.Intertwines Y U := by
  rw [← equivalent]
  constructor
  · intro h
    funext m i
    apply product_ext
    intro f
    obtain ⟨L,c,j,hc,hj⟩ := (X.axioms.suffix i).sub (Y.axioms.suffix i)
    have he (q : Fin m → SpaceTest) (hq : ∀ k, q k ∈ Reeh.smears V N) :
        c ([] ++ wordAt j q) = 0 := by
      rw [List.nil_append,hj,sub_apply,
        ← X.matches_kernels.products,← Y.matches_kernels.products,h i q hq,sub_self]
    have ht := hc.windows [] j (fun _ => V) (fun _ => N) (fun _ => hv) (fun _ => hne) he f
    rw [List.nil_append,hj,sub_apply] at ht
    exact sub_eq_zero.mp ht
  intro he n i f _
  rw [X.matches_kernels.products,Y.matches_kernels.products,he]

theorem euclidean_iff_unitary :
    X.axioms.SameSamples Y.axioms ↔ ∃! U : X.E ≃ₗᵢ[ℂ] Y.E, X.Intertwines Y U :=
  (X.axioms.samples_iff Y.axioms).trans equivalent

end OperatorTheory.System
end TensorWightman.QFT
