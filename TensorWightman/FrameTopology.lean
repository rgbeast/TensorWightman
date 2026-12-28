module

public import TensorWightman.Pullbacks
public import TensorWightman.Convolution

@[expose] public section

/-!
# The Poincaré topology and regular multiplets

We use the usual matrix topology on the proper orthochronous group.
An orbit of a field label may stay in a finite-dimensional subspace
even for infinitely many species. A finite continuous expansion on
a spanning set is enough.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace

namespace TensorWightman.QFT.Reconstruction
open Profile Wightman JointVacuum
open Corr (SpaceTest)

namespace Frame

instance : TopologicalSpace Frame := TopologicalSpace.induced coordinates inferInstance

def chart : Frame ≃ₜ Last.Proper × H4 where
  toEquiv := coordinates
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr (by
    simp only [Function.comp_def]
    exact continuous_id)

instance : FirstCountableTopology Frame := by
  let : FirstCountableTopology Last.Endomᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.firstCountableTopology
  let : FirstCountableTopology Last.Endomˣ := Units.isInducing_embedProduct.firstCountableTopology
  let : FirstCountableTopology Last.Proper :=
    TopologicalSpace.Subtype.firstCountableTopology _
  exact chart.isEmbedding.firstCountableTopology
instance : T2Space Frame := chart.symm.t2Space

lemma continuous_lin : Continuous lin := chart.continuous.fst
lemma continuous_offset : Continuous offset := chart.continuous.snd

lemma continuous_matrix : Continuous (fun g : Frame => g.lin.val.val) :=
  Units.continuous_val.comp (continuous_subtype_val.comp continuous_lin)

lemma continuous_inverse : Continuous (fun g : Frame => (g.lin.val⁻¹).val) :=
  Units.continuous_coe_inv.comp (continuous_subtype_val.comp continuous_lin)

instance : IsTopologicalGroup Frame where
  continuous_mul := by
    apply continuous_induced_rng.mpr
    have hm := continuous_subtype_val.comp continuous_lin
    exact ((hm.comp continuous_fst).mul (hm.comp continuous_snd) |>.subtype_mk _).prodMk
      (((continuous_matrix.comp continuous_fst).clm_apply
        (continuous_offset.comp continuous_snd)).add (continuous_offset.comp continuous_fst))
  continuous_inv := by
    apply continuous_induced_rng.mpr
    exact ((continuous_subtype_val.comp continuous_lin).inv |>.subtype_mk _).prodMk
      (continuous_inverse.clm_apply continuous_offset).neg

theorem continuous_test (f : SpaceTest) : Continuous (fun g : Frame => g.onTest f) := by
  have he := SchwartzIntegral.continuous_pullback inverseLinear
    continuous_inverse continuous_matrix f
  have ht := Products.joint (A := fun h : SpaceTest => fun a : H4 => translateTest a h)
    (fun _ _ a => map_add (translateTest a) _ _) (fun a => (translateTest a).continuous)
    translate_continuous_flat
  refine (ht.comp (he.prodMk continuous_offset)).congr (fun g => ?_)
  apply SchwartzMap.ext
  intro x
  rw [pullback]
  rfl

def testMap (g : Frame) : SpaceTest →L[ℂ] SpaceTest :=
  (translateTest g.offset).comp
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ g.inverseLinear)

lemma testMap_apply (g : Frame) (f : SpaceTest) : g.testMap f = g.onTest f := by
  apply SchwartzMap.ext
  intro x
  rw [pullback]
  rfl

theorem joint_test : Continuous (fun p : SpaceTest × Frame => p.2.onTest p.1) := by
  simp_rw [← testMap_apply]
  apply Products.joint (A := fun f : SpaceTest => fun g : Frame => g.testMap f)
    (fun _ _ g => map_add g.testMap _ _) (fun g => g.testMap.continuous)
  simpa only [testMap_apply] using! continuous_test

end Frame

variable {L : Type} [AddCommGroup L] [Module ℂ L]

namespace Labels

/-- A finite expansion for the orbit of one label. -/
structure Expansion (R : Labels L) (u : L) where
  I : Type
  [finite : Fintype I]
  v : I → L
  c : I → Last.Proper → ℂ
  continuous : ∀ i, Continuous (c i)
  expand : ∀ a, R.transform a u = ∑ i, c i a • v i

attribute [instance] Expansion.finite

def Regular (R : Labels L) := ∀ u, Nonempty (R.Expansion u)

namespace Expansion
variable {R : Labels L} {u v : L}

def zero (R : Labels L) : R.Expansion 0 where
  I := Empty
  v := Empty.elim
  c := Empty.elim
  continuous := fun i => Empty.elim i
  expand := by simp

def add (p : R.Expansion u) (q : R.Expansion v) : R.Expansion (u+v) where
  I := p.I ⊕ q.I
  v := Sum.elim p.v q.v
  c := Sum.elim p.c q.c
  continuous := by rintro (i|i); exact p.continuous i; exact q.continuous i
  expand := by
    intro a
    rw [map_add,p.expand,q.expand,Fintype.sum_sum_type]
    rfl

def smul (p : R.Expansion u) (z : ℂ) : R.Expansion (z • u) where
  I := p.I
  v := p.v
  c := fun i a => z * p.c i a
  continuous := fun i => continuous_const.mul (p.continuous i)
  expand := by
    intro a
    rw [map_smul,p.expand,Finset.smul_sum]
    simp only [smul_smul]

end Expansion

theorem regular_of_span (R : Labels L) {J : Type} (v : J → L)
    (hs : Submodule.span ℂ (range v) = ⊤) (he : ∀ i, R.Expansion (v i)) :
    R.Regular := by
  intro u
  have hu : u ∈ Submodule.span ℂ (range v) := hs.symm ▸ Submodule.mem_top
  refine TensorWightman.span_induction (p := fun x => Nonempty (R.Expansion x)) hu ?_
    ⟨Expansion.zero R⟩ ?_ ?_
  · rintro _ ⟨i,rfl⟩
    exact ⟨he i⟩
  · rintro _ _ ⟨p⟩ ⟨q⟩
    exact ⟨p.add q⟩
  · rintro c _ ⟨p⟩
    exact ⟨p.smul c⟩

end Labels
end TensorWightman.QFT.Reconstruction
