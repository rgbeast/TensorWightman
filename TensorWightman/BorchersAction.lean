module

public import TensorWightman.BorchersDomain
public import TensorWightman.PacketAlgebra

@[expose] public section

/-!
# The representation of the Borchers algebra on packets

Concatenation acts by composition, the vacuum packet acts as the
identity and the conjugate reversal is the formal adjoint. On every
vector of the common invariant domain the action is tempered in the
joint test. Matrix elements recover the given distributions.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.OperatorTheory.System
open Profile Tube Reconstruction JointVacuum
open ComponentData (ComponentList TestPacket packetStar concatenate elementaryPacket
  concatenate_assoc vacuum_left vacuum_right packetStar_twice Kernels ordered)
open Fields (Index)
open Corr (SpaceTest)

variable {Tag : Type} {r : Tag → ℕ} (X : System r) {n : ℕ}

theorem state_induction {p : X.borchers → Prop} (x : X.borchers)
    (basis : ∀ a, p (X.state a)) (zero : p 0)
    (add : ∀ x y, p x → p y → p (x + y))
    (smul : ∀ (c : ℂ) x, p x → p (c • x)) : p x := by
  have h : ∀ u : X.E, u ∈ X.borchers → ∃ y : X.borchers, (y : X.E) = u ∧ p y := by
    intro u hu
    refine TensorWightman.span_induction (p := fun v => ∃ y : X.borchers, (y : X.E) = v ∧ p y)
      hu ?_ ⟨0,rfl,zero⟩ ?_ ?_
    · rintro _ ⟨a,rfl⟩
      exact ⟨X.state a,rfl,basis a⟩
    · rintro _ _ ⟨v,rfl,hv⟩ ⟨w,rfl,hw⟩
      exact ⟨v+w,rfl,add _ _ hv hw⟩
    · rintro c _ ⟨v,rfl,hv⟩
      exact ⟨c • v,rfl,smul c _ hv⟩
  obtain ⟨y,he,hy⟩ := h x x.2
  exact (show y = x from Subtype.ext he) ▸ hy

theorem act_concat (a b : TestPacket r) :
    X.act (concatenate a b) = (X.act a).comp (X.act b) := by
  apply LinearMap.ext
  intro x
  induction x using X.state_induction with
  | basis c => rw [LinearMap.comp_apply,X.act_state,X.act_state,X.act_state,concatenate_assoc]
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | smul c x hx => rw [map_smul,map_smul,hx]

theorem act_one : X.act (ComponentData.vacuum r) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  induction x using X.state_induction with
  | basis c => rw [X.act_state,vacuum_left]; rfl
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | smul c x hx => rw [map_smul,map_smul,hx]

def ground : X.borchers := ⟨X.S.Ω,X.vacuum_borchers⟩

lemma ground_eq : X.ground = X.state (ComponentData.vacuum r) :=
  Subtype.ext X.packet_vacuum.symm

theorem act_ground (a : TestPacket r) : X.act a X.ground = X.state a := by
  rw [X.ground_eq,X.act_state,vacuum_right]

theorem action_exists_clm (i : Fin n → Index r) (x : X.borchers) :
    ∃ T : JointTest n →L[ℂ] X.E, ∀ F, T F = (X.act ⟨n,i,F⟩ x : X.E) := by
  induction x using X.state_induction with
  | basis a =>
    refine ⟨(X.joint X.Ω (Fin.append i a.labels)).comp (tensorLeft a.size a.test n),?_⟩
    intro F
    rw [X.act_state]
    rfl
  | zero => exact ⟨0,fun F => by simp⟩
  | add x y hx hy =>
    obtain ⟨A,ha⟩ := hx
    obtain ⟨B,hb⟩ := hy
    exact ⟨A+B,fun F => by rw [add_apply,map_add,Submodule.coe_add,ha,hb]⟩
  | smul c x hx =>
    obtain ⟨A,ha⟩ := hx
    exact ⟨c • A,fun F => by rw [smul_apply,map_smul,
      Submodule.coe_smul_of_tower,ha]⟩

def jointAction (i : Fin n → Index r) (x : X.borchers) : JointTest n →L[ℂ] X.E :=
  (X.action_exists_clm i x).choose

lemma jointAction_apply (i : Fin n → Index r) (x : X.borchers) (F : JointTest n) :
    X.jointAction i x F = (X.act ⟨n,i,F⟩ x : X.E) :=
  (X.action_exists_clm i x).choose_spec F

theorem act_linear (i : Fin n → Index r) :
    ∃! A : JointTest n →ₗ[ℂ] X.borchers →ₗ[ℂ] X.borchers, ∀ F, A F = X.act ⟨n,i,F⟩ := by
  let A : JointTest n →ₗ[ℂ] X.borchers →ₗ[ℂ] X.borchers :=
    { toFun := fun F => X.act ⟨n,i,F⟩
      map_add' := by
        intro F G
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        rw [LinearMap.add_apply,Submodule.coe_add,← X.jointAction_apply,← X.jointAction_apply,
          ← X.jointAction_apply,map_add]
      map_smul' := by
        intro c F
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        rw [LinearMap.smul_apply,Submodule.coe_smul_of_tower,← X.jointAction_apply,
          ← X.jointAction_apply,map_smul,RingHom.id_apply] }
  exact ⟨A,fun _ => rfl,fun _ h => LinearMap.ext h⟩

variable {X} {D : Kernels r}
namespace Matches
variable (h : X.Matches D)

include h in
theorem packet_value (a : TestPacket r) : ⟪X.S.Ω,X.packet a⟫_ℂ = D a.labels a.test := by
  have he : (innerSL ℂ X.S.Ω).comp (X.joint X.Ω a.labels) = D a.labels := by
    apply product_ext
    intro f
    rw [ContinuousLinearMap.comp_apply,X.joint_product]
    exact h.products a.labels f
  exact DFunLike.congr_fun he a.test

include h in
theorem packet_inner (a b : TestPacket r) :
    ⟪X.packet a,X.packet b⟫_ℂ = ComponentData.ordered D (packetStar a) b := by
  have he := X.act_pair a X.ground (X.state b)
  rw [X.act_ground,X.act_state] at he
  exact he.trans (h.packet_value (concatenate (packetStar a) b))

include h in
theorem matrix_element (a b c : TestPacket r) :
    ⟪(X.state a : X.E),(X.act b (X.state c) : X.E)⟫_ℂ =
      ComponentData.ordered D (packetStar a) (concatenate b c) := by
  rw [X.act_state]
  exact h.packet_inner _ _

end Matches
end TensorWightman.QFT.OperatorTheory.System
