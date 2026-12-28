module

public import TensorWightman.ComponentCluster
public import TensorWightman.StrongContinuity

@[expose] public section

/-!
# Tensor Wightman reconstruction from component distributions

The input is indexed by species and tensor components. The output
recovers all these joint tempered distributions with a strongly
continuous Poincaré action. The invariant polynomial domains are
uniquely identified, along with the fields and the vacuum.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.ComponentData.Data
open Profile Tube Reconstruction JointVacuum
open Fields (Index basis)
open TensorLabels (Space component labels vector adjoint)

variable {Tag : Type} {r : Tag → ℕ} {n : ℕ} (X : Data r)

structure Represents (M : Model (Space r)) : Prop where
  hermitian : ∀ i, M.fields.adjointLabel (component i) = component i
  tensor : ∀ g i, M.fields.onLabels g (component i) =
    Wightman.contract component (Fields.act (TensorLabels.vector (M.frame g).lin) (basis i))
  vacuum : ∀ {n : ℕ} (i : Fin n → Index r), M.distribution (component ∘ i) = X.D i

variable {X} {M N : Model (Space r)}

namespace Represents
variable (h : X.Represents M)

include h in
lemma adjoint_eq : M.fields.adjointLabel = adjoint r := by
  apply LinearMap.ext
  intro u
  have hu : u ∈ Submodule.span ℂ (range (component (r := r))) :=
    (TensorLabels.span r).symm ▸ Submodule.mem_top
  refine TensorWightman.span_induction
    (p := fun x => M.fields.adjointLabel x = adjoint r x) hu ?_ ?_ ?_ ?_
  · rintro _ ⟨i,rfl⟩
    rw [h.hermitian,TensorLabels.hermitian]
  · simp
  · intro x y hx hy
    rw [map_add,map_add,hx,hy]
  · intro z x hx
    rw [map_smulₛₗ,map_smulₛₗ,hx]

include h in
lemma labels_eq (g : M.data.M.G) :
    M.fields.onLabels g = (labels r).onLabel (M.frame g) := by
  have he : (M.fields.onLabels g).toLinearMap = ((labels r).onLabel (M.frame g)).toLinearMap :=
    TensorLabels.on_components (fun i =>
      (h.tensor g i).trans (TensorLabels.transform_component (M.frame g).lin i).symm)
  exact LinearEquiv.ext fun u => DFunLike.congr_fun he u

include h in
theorem realizes : M.Realizes X.distributions (labels r) where
  adjoint := h.adjoint_eq
  adjoint_action := TensorLabels.compatible
  action := h.labels_eq
  vacuum := by
    intro n u
    have hi : Involutive M.fields.adjointLabel := h.adjoint_eq.symm ▸ TensorLabels.involutive r
    have hm : Slots (RingHom.id ℂ) (fun v : Fin n → Space r => M.distribution v) :=
      (M.distributions hi).linear
    have hx : Slots (RingHom.id ℂ) (fun v : Fin n → Space r => X.distributions.D v) :=
      X.distributions.linear
    exact hm.ext hx (fun i => (h.vacuum i).trans (X.recovers i).symm) u

include h in
theorem strongly_continuous :
    Continuous (fun p : Frame × M.Space => M.poincare p.1 p.2) :=
  h.realizes.joint_poincare (TensorLabels.regular r)

include h in
theorem unique_unitary (k : X.Represents N) :
    ∃! U : M.Space ≃ₗᵢ[ℂ] N.Space, Model.Intertwines (M := M) (N := N) U :=
  h.realizes.unique_intertwiner k.realizes

end Represents

theorem represents_iff : X.Represents M ↔ M.Realizes X.distributions (labels r) := by
  refine ⟨Represents.realizes,fun h => ⟨?_,?_,?_⟩⟩
  · intro i
    rw [h.adjoint]
    exact TensorLabels.hermitian i
  · intro g i
    rw [h.action]
    exact TensorLabels.transform_component _ _
  · intro n i
    rw [h.vacuum,X.recovers]

variable (X) in
theorem realizable_iff : X.Axioms ↔ ∃ M : Model (Space r), X.Represents M := by
  rw [X.axioms_iff,X.distributions.standard_iff_realizable]
  exact exists_congr (fun _ => represents_iff.symm)

/-- An explicit construction that can be passed to downstream theorems. -/
def model (h : X.Axioms) : Model (Space r) := JointVacuum.model (X.word_iff.mp h)

theorem represents (h : X.Axioms) : X.Represents (model h) :=
  represents_iff.mpr (X.distributions.realizes_fromWords (X.word_iff.mp h))

theorem recovery (h : X.Axioms) (i : Fin n → Index r) :
    (model h).distribution (component ∘ i) = X.D i := (represents h).vacuum i

theorem reconstruction (h : X.Axioms) :
    ∃ M : Model (Space r), X.Represents M ∧
      Continuous (fun p : Frame × M.Space => M.poincare p.1 p.2) ∧
      ∀ N : Model (Space r), X.Represents N →
        ∃! U : M.Space ≃ₗᵢ[ℂ] N.Space, Model.Intertwines (M := M) (N := N) U :=
  ⟨model h,represents h,(represents h).strongly_continuous,
    fun _ hn => (represents h).unique_unitary hn⟩

end TensorWightman.QFT.ComponentData.Data
