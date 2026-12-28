module

public import TensorWightman.OperatorIdentity

@[expose] public section

/-!
# Unitary equivalence of all joint packet operators

A unitary intertwining the single components on polynomials already
identifies the invariant packet domains and intertwines every packet
on those domains. It also identifies the closed graphs on their full
domains. The latter closures are taken from the polynomial domains.
-/

noncomputable section
open Function Set
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.OperatorTheory.System.Intertwines
open Profile Tube Reconstruction JointVacuum
open ComponentData (TestPacket concatenate)

variable {Tag : Type} {r : Tag → ℕ} {X Y : System r} {U : X.E ≃ₗᵢ[ℂ] Y.E}
    (h : X.Intertwines Y U)

include h in
theorem packets (a : TestPacket r) : U (X.packet a) = Y.packet a := by
  have he : U.toLinearIsometry.toContinuousLinearMap.comp (X.joint X.Ω a.labels) =
      Y.joint Y.Ω a.labels := by
    apply product_ext
    intro f
    exact (congrArg U (X.packet_product a.labels f)).trans
      ((h.words _).trans (Y.packet_product _ _).symm)
  exact DFunLike.congr_fun he a.test

include h in
theorem symm : Y.Intertwines X U.symm := by
  have hh := h.target.intertwines X.matches_kernels
  have he : U.symm = h.target.unitary X.matches_kernels := by
    refine Eq.trans (congrArg LinearIsometryEquiv.symm h.canonical) ?_
    exact (X.matches_kernels.represents.realizes X.axioms).unitary_inverse
      (h.target.represents.realizes X.axioms)
  rw [he]
  exact hh

include h in
theorem maps : MapsTo U (X.borchers : Set X.E) Y.borchers := by
  intro v hv
  refine TensorWightman.span_induction (p := fun x => U x ∈ Y.borchers) hv ?_ ?_ ?_ ?_
  · rintro _ ⟨a,rfl⟩
    rw [h.packets]
    exact Y.packet_mem _
  · simp
  · intro x y hx hy
    rw [map_add]
    exact Y.borchers.add_mem hx hy
  · intro c x hx
    rw [map_smul]
    exact Y.borchers.smul_mem c hx

include h in
theorem packet_domain (x : X.E) : x ∈ X.borchers ↔ U x ∈ Y.borchers :=
  ⟨fun hx => h.maps hx,fun hy => by simpa using! h.symm.maps hy⟩

def onDomain (h : X.Intertwines Y U) : X.borchers →ₗ[ℂ] Y.borchers :=
  (U.toLinearEquiv.toLinearMap.comp X.borchers.subtype).codRestrict Y.borchers
    (fun x => h.maps x.2)

lemma on_state (a : TestPacket r) : h.onDomain (X.state a) = Y.state a :=
  Subtype.ext (h.packets a)

theorem action (a : TestPacket r) (x : X.borchers) :
    h.onDomain (X.act a x) = Y.act a (h.onDomain x) := by
  induction x using X.state_induction with
  | basis b => rw [X.act_state,h.on_state,h.on_state,Y.act_state]
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | smul c x hx => rw [map_smul,map_smul,map_smul,map_smul,hx]

include h in
lemma map_closed (a : TestPacket r) {x y : X.E}
    (hx : (x,y) ∈ (X.packetOperator a).closure.graph) :
    (U x,U y) ∈ (Y.packetOperator a).closure.graph := by
  rw [← X.action_closure] at hx
  rw [← Y.action_closure]
  refine Unbounded.map_closed_graph (X.action_closable a) (Y.action_closable a)
    U.toLinearIsometry.toContinuousLinearMap (fun u => ?_) hx
  apply (LinearPMap.mem_graph_iff _).mpr
  exact ⟨h.onDomain u,rfl,congrArg (fun z : Y.borchers => (z : Y.E)) (h.action a u).symm⟩

include h in
theorem closed_joint (a : TestPacket r) (x y : X.E) :
    (x,y) ∈ (X.packetOperator a).closure.graph ↔
    (U x,U y) ∈ (Y.packetOperator a).closure.graph := by
  refine ⟨h.map_closed a,fun hx => ?_⟩
  simpa only [LinearIsometryEquiv.symm_apply_apply] using! h.symm.map_closed a hx

end TensorWightman.QFT.OperatorTheory.System.Intertwines
