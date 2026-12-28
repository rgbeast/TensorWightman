module

public import TensorWightman.FiniteSamples

@[expose] public section

/-!
# Comparison of individual Euclidean vectors

We compare scalar matrix elements in two different Hilbert spaces.
Equality on the rational points of one Euclidean window continues
to equality of all matrix elements of the corresponding word. Both
the vacuum and excited vectors can occur on the left.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Tube Multi JointVacuum EuclideanStates
open ComponentData (Kernels WightmanAxioms RationalPoints embed sample_sequence)
open Fields (Index basis)
open TensorLabels (component)
open Corr (SpaceTest)

variable {n : ℕ} {Tag : Type} {r : Tag → ℕ} {D B : Kernels r}

namespace Wightman.System
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E} {W : System d L}
  {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {b : Last.Data G} {Z : System b L}

lemma letters_scaled (W : System d L) (i : Fin n → L) (c : Fin n → ℂ)
    (f : Fin n → SpaceTest) :
    W.letters (fun j => c j • i j) f = (∏ j, c j) • W.letters i f := by
  induction n with
  | zero => simp only [letters,List.ofFn_zero,Finset.prod_of_isEmpty,one_smul]
  | succ n ih =>
    rw [W.cons,W.cons,Fin.prod_univ_succ]
    have ht : Fin.tail (fun j => c j • i j) =
        fun j => Fin.tail c j • Fin.tail i j := rfl
    rw [ht,ih,map_smul W.field,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,smul_smul]
    rfl

lemma point_compare (hw : W.Fixed) (hz : Z.Fixed) (i : Fin n → L) (V : Window n)
    (v : E) (w : G)
    (he : ∀ q : RationalPoints n, embed q ∈ V.region →
      ⟪v,W.point i (Multi.delta n (embed q))⟫_ℂ = ⟪w,Z.point i (Multi.delta n (embed q))⟫_ℂ) :
    Cone.scalar (W.distribution i) v = Cone.scalar (Z.distribution i) w := by
  apply sub_eq_zero.mp
  apply Cone.patch_unique (B := V.patch)
  · intro F hc hs
    rw [sub_apply,W.spectral hw i v F hc hs,Z.spectral hz i w F hc hs,
      sub_zero]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨s,ht⟩ := sample_sequence x
  have h₁ := (W.analytic i v _ (V.inside hx)).continuousAt.tendsto.comp
    ((Multi.delta n).continuous.continuousAt.tendsto.comp ht)
  have h₂ := (Z.analytic i w _ (V.inside hx)).continuousAt.tendsto.comp
    ((Multi.delta n).continuous.continuousAt.tendsto.comp ht)
  rw [sub_apply]
  apply sub_eq_zero.mpr
  apply tendsto_nhds_unique (h₁.congr' _) h₂
  filter_upwards [ht.eventually (V.isOpen.eventually_mem hx)] with j hj
  exact he _ hj

lemma letters_compare (hw : W.Fixed) (hz : Z.Fixed) (i : Fin n → L)
    (c : Fin n → ℂ) (hc : ∀ j, c j ≠ 0) (V : Window n) (v : E) (w : G)
    (he : ∀ q : RationalPoints n, embed q ∈ V.region →
      ⟪v,W.point (fun j => c j • i j) (Multi.delta n (embed q))⟫_ℂ =
        ⟪w,Z.point (fun j => c j • i j) (Multi.delta n (embed q))⟫_ℂ)
    (f : Fin n → SpaceTest) :
    ⟪v,(W.letters i f : E)⟫_ℂ = ⟪w,(Z.letters i f : G)⟫_ℂ := by
  have h := point_compare hw hz (fun j => c j • i j) V v w he
  have ht := DFunLike.congr_fun h (flip n (Lists.elementary (JointVacuum.transform ∘ f)))
  have hf : smear ∘ (JointVacuum.transform ∘ f) = f := funext fun j => smear_transform (f j)
  simp only [Cone.scalar,ContinuousLinearMap.comp_apply,on_products,hf,letters_scaled,
    Submodule.coe_smul_of_tower,map_smul,smul_eq_mul] at ht
  exact mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr (fun j _ => hc j)) ht

end Wightman.System

namespace ComponentData.WightmanAxioms
open Wightman.Multiplet
variable (h : WightmanAxioms D) (k : WightmanAxioms B)

lemma os_point (V : Windows (Index r)) (s : Sample V) :
    h.osVector (configuration s) =
      h.reconstruct.fields.system.point
        (fun j => Wightman.Multiplet.phase (s.2.1 j) • (component ∘ s.2.1) j) (Multi.delta s.1 (embed s.2.2.val)) := by
  have he : h.fields.label ∘ (basis ∘ s.2.1) =
      fun j => Wightman.Multiplet.phase (s.2.1 j) • (component ∘ s.2.1) j :=
    funext fun j => h.fields.label_basis (s.2.1 j)
  rw [← he]
  exact h.fields.os_pack (TensorExample.translations h.words) _ ((V s.2.1).inside s.2.2.property)

theorem compare_row (V : Windows (Index r)) (i : Fin n → Index r)
    (v : h.reconstruct.Space) (w : k.reconstruct.Space)
    (he : ∀ q : RationalPoints n, ∀ hq : embed q ∈ (V i).region,
      ⟪v,h.osVector (configuration (V := V) ⟨n,i,q,hq⟩)⟫_ℂ =
      ⟪w,k.osVector (configuration (V := V) ⟨n,i,q,hq⟩)⟫_ℂ)
    (f : Fin n → SpaceTest) :
    ⟪v,h.reconstruct.ket (wordAt (component ∘ i) f)⟫_ℂ =
    ⟪w,k.reconstruct.ket (wordAt (component ∘ i) f)⟫_ℂ := by
  have hh : ∀ s : Sample V, h.osVector (configuration s) = _ := h.os_point V
  have hk : ∀ s : Sample V, k.osVector (configuration s) = _ := k.os_point V
  have ha := Wightman.System.letters_compare
    (W := h.reconstruct.fields.system) (Z := k.reconstruct.fields.system)
    (TensorExample.translations h.words) (TensorExample.translations k.words)
    (component ∘ i) (fun j => Wightman.Multiplet.phase (i j)) (fun j => phase_ne (i j)) (V i) v w
    (fun q hq => by simpa only [hh,hk] using! he q hq) f
  simp only [Wightman.System.letters,Wightman.FieldsOn.same_words] at ha
  exact ha

end ComponentData.WightmanAxioms
end TensorWightman.QFT
