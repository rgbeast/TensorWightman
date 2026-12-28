module

public import TensorWightman.Closable

@[expose] public section

/-!
# Covariance and uniqueness for closed fields

The graphs of the closures on the polynomial domains transform
covariantly. A unitary between realizations identifies these closed
operators, including their possibly larger domains.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Wightman Reconstruction
open Corr (SpaceTest)

namespace Unbounded
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem map_closed_graph {T : E →ₗ.[ℂ] E} {S : F →ₗ.[ℂ] F}
    (ht : T.IsClosable) (hs : S.IsClosable) (U : E →L[ℂ] F)
    (h : ∀ x : T.domain, (U x,U (T x)) ∈ S.graph) {x y : E}
    (hx : (x,y) ∈ T.closure.graph) : (U x,U y) ∈ S.closure.graph := by
  let f (p : E × E) := (U p.1,U p.2)
  have hf : Continuous f := (U.continuous.comp continuous_fst).prodMk
    (U.continuous.comp continuous_snd)
  have hc : (T.graph : Set (E × E)) ⊆ f ⁻¹' (S.closure.graph : Set (F × F)) := by
    intro p hp
    obtain ⟨u,rfl⟩ := T.mem_graph_iff'.mp hp
    exact LinearPMap.le_graph_of_le S.le_closure (h u)
  rw [← ht.graph_closure_eq_closure_graph] at hx
  exact closure_minimal hc (hs.closure_isClosed.preimage hf) hx

end Unbounded

namespace JointVacuum.Model.Realizes
variable {L : Type} [AddCommGroup L] [Module ℂ L]
    {M N : Model L} {R : Labels L} {S : Distributions L}
    (h : M.Realizes S R) (k : N.Realizes S R)

lemma unitary_closed_field_map (i : L) (f : SpaceTest) {x y : M.Space}
    (hx : (x,y) ∈ (M.fields.coreOperator i f).closure.graph) :
    (h.unitary k x,h.unitary k y) ∈ (N.fields.coreOperator i f).closure.graph := by
  refine Unbounded.map_closed_graph (M.fields.core_closable i f) (N.fields.core_closable i f)
    (h.unitary k).toLinearIsometry.toContinuousLinearMap (fun u => ?_) hx
  apply (LinearPMap.mem_graph_iff _).mpr
  exact ⟨h.coreEquiv k u,rfl,congrArg (fun p : N.fields.core => p.val)
    (h.unitary_field k i f u).symm⟩

theorem unitary_closed_field (i : L) (f : SpaceTest) (x y : M.Space) :
    (x,y) ∈ (M.fields.coreOperator i f).closure.graph ↔
    (h.unitary k x,h.unitary k y) ∈ (N.fields.coreOperator i f).closure.graph := by
  refine ⟨h.unitary_closed_field_map k i f,fun hx => ?_⟩
  have he := k.unitary_closed_field_map h i f hx
  rwa [← h.unitary_inverse,LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.symm_apply_apply] at he

include h in
lemma poincare_mul (a b : Frame) : M.poincare (a*b) = (M.poincare a).comp (M.poincare b) := by
  simp_rw [← h.action_eq]
  exact h.cyclic.comp h.conditions.covariant a b

include h in
lemma poincare_one (x : M.Space) : M.poincare 1 x = x := by
  rw [← h.action_eq,h.cyclic.identity]
  rfl

include h in
lemma poincare_inverse (g : Frame) (x : M.Space) :
    M.poincare g⁻¹ (M.poincare g x) = x := by
  rw [← ContinuousLinearMap.comp_apply,← h.poincare_mul,inv_mul_cancel,h.poincare_one]

include h in
theorem covariance_map (g : Frame) (i : L) (f : SpaceTest) {x y : M.Space}
    (hx : (x,y) ∈ (M.fields.coreOperator i f).closure.graph) :
    (M.poincare g x,M.poincare g y) ∈
      (M.fields.coreOperator (R.onLabel g i) (g.onTest f)).closure.graph := by
  refine Unbounded.map_closed_graph (M.fields.core_closable i f) (M.fields.core_closable _ _)
    (M.poincare g) (fun u => ?_) hx
  have he := M.fields.system.covariance (M.element g) i f u
  have ht : M.fields.system.onTests (M.element g) f = g.onTest f := by
    change M.fields.onTests (M.element g) f = _
    rw [Cluster.Compatible.tests]
    exact congrArg (fun z : Frame => z.onTest f) (M.frame_element g)
  have ha : M.fields.system.onLabels (M.element g) = R.onLabel g :=
    (h.action _).trans (congrArg R.onLabel (M.frame_element g))
  rw [ht,ha] at he
  apply (LinearPMap.mem_graph_iff _).mpr
  exact ⟨⟨M.poincare g u,M.fields.core_invariant (M.element g) u.property⟩,rfl,he.symm⟩

include h in
theorem closed_covariance (g : Frame) (i : L) (f : SpaceTest) (x y : M.Space) :
    (x,y) ∈ (M.fields.coreOperator i f).closure.graph ↔
      (M.poincare g x,M.poincare g y) ∈
        (M.fields.coreOperator (R.onLabel g i) (g.onTest f)).closure.graph := by
  refine ⟨h.covariance_map g i f,fun hx => ?_⟩
  have he := h.covariance_map g⁻¹ (R.onLabel g i) (g.onTest f) hx
  have hl : R.onLabel 1 i = i := R.onLabel_move 0 i
  have ht : Frame.onTest 1 f = f := by
    apply SchwartzMap.ext
    intro p
    change (Frame.move 0).onTest f p = f p
    rw [Frame.test_move,shift_value,sub_zero]
  rwa [h.poincare_inverse,h.poincare_inverse,← R.onLabel_mul,← Frame.test_mul,inv_mul_cancel,hl,ht]
    at he

end JointVacuum.Model.Realizes
end TensorWightman.QFT
