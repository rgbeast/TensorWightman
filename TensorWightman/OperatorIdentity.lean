module

public import TensorWightman.PacketSeparating

@[expose] public section

/-!
# Detecting joint operator identities from vacuum data

For a finite linear combination of compact joint packets, a single
Gram norm tests whether the combination is zero on the entire original
invariant domain. The arities and tensor labels may all be different.
Only the passage from the vacuum to a total family needs localization.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Tube Reconstruction JointVacuum
open ComponentData (ComponentList TestPacket elementaryPacket InRegion Kernels packetStar)

variable {Tag : Type} {r : Tag → ℕ} {D : Kernels r} {I : Type} [Fintype I]

def ComponentData.gramNormSq (D : Kernels r) (p : I → TestPacket r) (c : I → ℂ) : ℂ :=
  ∑ i, ∑ j, conj (c i) * c j * ComponentData.ordered D (packetStar (p i)) (p j)

namespace OperatorTheory.System

variable (X : System r) (p : I → TestPacket r) (c : I → ℂ)

def jointSum (x : X.domain) : X.E :=
  ∑ i, c i • X.joint x (p i).labels (p i).test

theorem jointSum_pair (x y : X.domain) :
    ⟪X.jointSum p c x,(y : X.E)⟫_ℂ =
      ⟪(x : X.E),X.jointSum (packetStar ∘ p) (conj ∘ c) y⟫_ℂ := by
  simp only [jointSum,sum_inner,inner_sum,inner_smul_left,inner_smul_right,
    X.joint_pair,comp_apply,packetStar]
  rfl

lemma jointSum_core (l : ComponentList r) :
    X.jointSum p c (polynomial X.field X.Ω l) =
      (X.combination p c (X.basisVector l) : X.E) := by
  simp only [jointSum,combination,LinearMap.sum_apply,LinearMap.smul_apply,
    Submodule.coe_sum,Submodule.coe_smul_of_tower]
  exact Finset.sum_congr rfl fun i _ => congrArg (c i • ·)
    (X.act_original (p i) (X.basisVector l) (polynomial X.field X.Ω l) (X.ket_mem l) rfl).symm

theorem jointSum_zero_iff :
    (∀ x, X.jointSum p c x = 0) ↔ X.combination p c = 0 := by
  constructor
  · intro h
    apply X.test_on_words (X.combination_adjointable p c) Adjointable.zero
    intro l
    apply Subtype.ext
    exact (X.jointSum_core p c l).symm.trans (h _)
  intro h x
  apply Products.ext X.dense
  intro y
  have hz : X.jointSum (packetStar ∘ p) (conj ∘ c) y = 0 := by
    apply X.basis_total.test
    intro l
    change ⟪(polynomial X.field X.Ω l : X.E),_⟫_ℂ = 0
    rw [← X.jointSum_pair,X.jointSum_core,h,LinearMap.zero_apply,Submodule.coe_zero,inner_zero_left]
  rw [← inner_conj_symm,X.jointSum_pair,hz,inner_zero_right,map_zero,inner_zero_right]

theorem joint_separating (hp : ∀ i, HasCompactSupport ⇑(p i).test) :
    (∀ x, X.jointSum p c x = 0) ↔ X.jointSum p c X.Ω = 0 :=
  (X.jointSum_zero_iff p c).trans (X.packet_separating hp)

theorem polynomial_separating (l : I → ComponentList r) (hl : ∀ i, Cluster.Compact (l i)) :
    (∀ x, ∑ i, c i • (X.operator (l i) x : X.E) = 0) ↔ ∑ i, c i • X.ket (l i) = 0 := by
  constructor
  · intro h
    simpa only [X.operator_apply,ket] using! h X.Ω
  intro hz
  have hv : ∑ i, c i • X.packet (elementaryPacket (l i)) = 0 := by
    simp only [X.elementary,hz]
  obtain ⟨B,hB⟩ := (eventually_all.mpr fun i => Reeh.eventually_within (hl i)).exists
  let U := ComponentData.interior (B+1)
  have hp : ∀ i, InRegion U (elementaryPacket (l i)) := by
    intro i
    apply ComponentData.elementary_region
    intro a ha
    have he := hB i a ha
    exact ⟨he.1,fun y hy => lt_of_le_of_lt (he.2 y hy) (lt_add_one _)⟩
  have he := X.region_separating (ComponentData.interior_open (B+1))
    (Reeh.exterior_open (B+1)) (Reeh.exterior_inhabited _)
    (ComponentData.exterior_separated _) hp (c := c) hv
  intro x
  have hn := (X.jointSum_zero_iff (fun i => elementaryPacket (l i)) c).mpr he x
  refine Eq.trans ?_ hn
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (c i • ·)
  simpa only [letters,ComponentData.elementary_at,X.operator_apply,elementaryPacket] using!
    (X.joint_product x (Prod.fst ∘ (l i).get) (Prod.snd ∘ (l i).get)).symm

namespace Matches
variable {X} (h : X.Matches D)

include h in
theorem packet_norm :
    ComponentData.gramNormSq D p c =
      ⟪∑ i, c i • X.packet (p i),∑ i, c i • X.packet (p i)⟫_ℂ := by
  rw [sum_inner]
  simp only [ComponentData.gramNormSq,inner_sum,inner_smul_left,inner_smul_right,
    h.packet_inner,mul_assoc,mul_left_comm]

include h in
theorem identity_iff (hp : ∀ i, HasCompactSupport ⇑(p i).test) :
    (∀ x, X.jointSum p c x = 0) ↔ ComponentData.gramNormSq D p c = 0 := by
  rw [X.joint_separating p c hp,h.packet_norm,inner_self_eq_zero]
  rfl

end Matches
end OperatorTheory.System
end TensorWightman.QFT
