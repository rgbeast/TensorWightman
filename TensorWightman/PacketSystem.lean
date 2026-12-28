module

public import TensorWightman.PacketFields

@[expose] public section

/-!
# Reconstruction on the joint packet domain

Applying the joint kernel construction to the enlarged system
recovers exactly the packet action. Its domain is already spanned
by its own joint vacuum packets. This version therefore needs no
extra domain assumptions to iterate the joint operators.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.OperatorTheory
open Profile Tube Reconstruction JointVacuum
open ComponentData (ComponentList TestPacket elementaryPacket elementary_append
  concatenate Indices reindex Kernels WightmanAxioms)
open Fields (Index)
open TensorLabels (coefficient)
open Corr (SpaceTest)

variable {Tag : Type} {r : Tag → ℕ} {n : ℕ} {D : Kernels r}

namespace System
variable (X : System r)

theorem elementary_action (l : ComponentList r) (x : X.borchers) :
    polynomial X.packetFields x l = X.act (elementaryPacket l) x := by
  induction l with
  | nil =>
    have he : elementaryPacket ([] : ComponentList r) = ComponentData.vacuum r := by
      simp only [elementaryPacket,ComponentData.vacuum]
      apply ComponentData.packet_ext rfl
      · rw [List.ofFn_zero,List.ofFn_zero]
      intro y
      exact (empty_product (Prod.snd ∘ ([] : ComponentList r).get) _).trans
        (empty_product 0 y).symm
    rw [he,X.act_one]
    rfl
  | cons a l ih =>
    obtain ⟨i,f⟩ := a
    rw [polynomial,X.packetFields_apply,ih,← LinearMap.comp_apply,← X.act_concat,← elementary_append]
    rfl

theorem onPackets_joint (x : X.borchers) (i : Fin n → Index r) :
    X.onPackets.joint x i = X.jointAction i x := by
  apply product_ext
  intro f
  refine (X.onPackets.joint_product x i f).trans ?_
  change (polynomial X.packetFields x (wordAt i f) : X.E) = X.jointAction i x (product f)
  rw [X.jointAction_apply]
  rw [X.elementary_action,ComponentData.elementary_word]

theorem jointAction_covariance (x : X.borchers) (g : Frame) (i : Fin n → Index r)
    (F : JointTest n) :
    X.S.U g (X.act ⟨n,i,F⟩ x) = ∑ b : Indices i, (∏ k, coefficient (i k) (b k) g.lin) •
      (X.act ⟨n,reindex i b,JointVacuum.act n g F⟩ (X.transport g x) : X.E) := by
  have he := X.onPackets.joint_covariance x g i F
  simp only [X.onPackets_joint] at he
  simp only [← X.jointAction_apply]
  refine he.trans ?_
  refine Finset.sum_congr rfl (fun b _ => ?_)
  exact congrArg (fun t : X.E => (∏ k, coefficient (i k) (b k) g.lin) • t)
    (DFunLike.congr_fun (X.onPackets_joint (X.transport g x) (reindex i b))
      (JointVacuum.act n g F))

theorem onPackets_packet (a : TestPacket r) : X.onPackets.packet a = X.packet a := by
  change X.onPackets.joint X.ground a.labels a.test = _
  refine (DFunLike.congr_fun (X.onPackets_joint X.ground a.labels) a.test).trans ?_
  change X.jointAction a.labels X.ground a.test = X.packet a
  rw [X.jointAction_apply,X.act_ground]
  rfl

theorem onPackets_domain : X.onPackets.domain = X.onPackets.borchers := by
  change X.borchers = Submodule.span ℂ (range X.onPackets.packet)
  rw [funext X.onPackets_packet]
  rfl

theorem onPackets_stable (a : TestPacket r) (x : X.onPackets.domain) :
    X.onPackets.joint x a.labels a.test ∈ X.onPackets.domain := by
  erw [X.onPackets_joint x a.labels]
  change X.jointAction a.labels x a.test ∈ X.borchers
  erw [X.jointAction_apply a.labels x a.test]
  exact (X.act _ x).2

end System

/-- An operator realization generated algebraically by all joint vacuum packets. -/
theorem packet_reconstruction (h : WightmanAxioms D) :
    ∃ X : System r, X.Matches D ∧ @System.kernels _ r X = @D ∧ X.domain = X.borchers ∧
      (∀ (a : TestPacket r) (x : X.domain), X.joint x a.labels a.test ∈ X.domain) ∧
      ∀ Y : System r, Y.Matches D → ∃! U : X.E ≃ₗᵢ[ℂ] Y.E, X.Intertwines Y U := by
  let X := reconstruct h
  have ha : X.Matches D := onCore_matches h.represents
  have hb := X.onPackets_matches ha
  exact ⟨X.onPackets,hb,hb.recovery,X.onPackets_domain,X.onPackets_stable,fun _ => hb.uniqueness⟩

end TensorWightman.QFT.OperatorTheory
