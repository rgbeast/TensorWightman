module

public import TensorWightman.JointLocality
public import TensorWightman.LocalCyclicity

@[expose] public section

/-!
# Local packets and commutants on the invariant domain

A formally adjointable operator commuting with single fields in an
open set commutes with all packets supported in that set. In particular
spacelike separated open regions give commuting actions for arbitrary
joint tests without a product or compactness hypothesis.
-/

noncomputable section
open Function Set Filter Topology Metric
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Tube Reconstruction JointVacuum
open ComponentData (ComponentList TestPacket elementaryPacket)
open Fields (Index)
open Corr (SpaceTest)
open Reeh (Inside Localized)

variable {Tag : Type} {r : Tag → ℕ} {n : ℕ} {U V : Set H4}

namespace JointVacuum

def box (n : ℕ) (U : Set H4) := {x : Positions n | ∀ k, x k ∈ U}

lemma box_open (n : ℕ) (hu : IsOpen U) : IsOpen (box n U) := by
  have he : box n U = ⋂ k : Fin n, (fun x : Positions n => x k) ⁻¹' U :=
    by ext x; simp [box]
  rw [he]
  exact isOpen_iInter_of_finite (fun k => hu.preimage (continuous_apply k))

lemma probes_inside {x : Positions n} {k : ℕ} (h : closedBall x (1 / (k+1 : ℝ)) ⊆ box n U)
    (j : Fin n) : Inside U (probes x k j) := by
  refine ⟨probes_compact _ _ _,fun y hy => ?_⟩
  have hq : update x j y ∈ closedBall x (1 / (k+1 : ℝ)) := by
    apply mem_closedBall.mpr
    apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    by_cases hi : i = j
    · subst i
      rw [update_self]
      exact probes_small hy
    rw [update_of_ne hi,dist_self]
    positivity
  exact update_self j y x ▸ h hq j

end JointVacuum

namespace ComponentData

def InRegion (U : Set H4) (a : TestPacket r) : Prop := tsupport a.test ⊆ box a.size U

theorem elementary_region {l : ComponentList r} (hl : Localized U l) :
    InRegion U (elementaryPacket l) := by
  intro x hx k
  exact (hl _ (List.get_mem l k)).2 (product_support (Prod.snd ∘ l.get) k hx)

end ComponentData

namespace OperatorTheory.System
open ComponentData (InRegion)
variable (X : System r)

def CommutesIn (U : Set H4) (A : X.borchers →ₗ[ℂ] X.borchers) : Prop :=
  ∀ i f, Inside U f → ∀ x, A (X.packetFields i f x) = X.packetFields i f (A x)

lemma commutes_product {A : X.borchers →ₗ[ℂ] X.borchers} (h : X.CommutesIn U A)
    (i : Fin n → Index r) (f : Fin n → SpaceTest) (hf : ∀ k, Inside U (f k))
    (x : X.borchers) :
    A (X.act ⟨n,i,product f⟩ x) = X.act ⟨n,i,product f⟩ (A x) := by
  rw [← ComponentData.elementary_word,← X.elementary_action,← X.elementary_action]
  induction n with
  | zero => simp only [wordAt_zero,polynomial]
  | succ n ih =>
    rw [wordAt_succ,polynomial,polynomial,h _ _ (hf 0),
      ih (Fin.tail i) (Fin.tail f) (fun k => hf k.succ)]

theorem commutes_packet {A : X.borchers →ₗ[ℂ] X.borchers} (ha : Adjointable A)
    (hu : IsOpen U) (h : X.CommutesIn U A) (a : TestPacket r) (hf : InRegion U a)
    (x : X.borchers) : A (X.act a x) = X.act a (A x) := by
  obtain ⟨n,i,F⟩ := a
  apply Subtype.ext
  apply Products.ext X.borchers_dense
  intro y
  obtain ⟨z,hz⟩ := ha y
  have ht (v : X.borchers) : ⟪(y : X.E),(A v : X.E)⟫_ℂ = ⟪(z : X.E),(v : X.E)⟫_ℂ := by
    rw [← inner_conj_symm,hz,inner_conj_symm]
  let T := (innerSL ℂ (z : X.E)).comp (X.jointAction i x) -
    (innerSL ℂ (y : X.E)).comp (X.jointAction i (A x))
  have he : T F = 0 := by
    apply vanishes_on_open T (box_open n hu) _ F hf
    intro p k hk
    change ⟪(z : X.E),X.jointAction i x (product (probes p k))⟫_ℂ -
      ⟪(y : X.E),X.jointAction i (A x) (product (probes p k))⟫_ℂ = 0
    rw [X.jointAction_apply,X.jointAction_apply,← ht,
      X.commutes_product h _ _ (probes_inside hk),sub_self]
  rw [ht,← X.jointAction_apply,← X.jointAction_apply]
  exact sub_eq_zero.mp he

theorem spacelike_commutant (hu : IsOpen U)
    (hs : ∀ x ∈ U, ∀ y ∈ V, Last.square (x-y) < 0) {a : TestPacket r}
    (ha : InRegion U a) : X.CommutesIn V (X.act a) := by
  intro j g hg x
  have hc : X.CommutesIn U (X.packetFields j g) := by
    intro i f hf v
    exact (X.packetFields_local i j f g (fun p hp q hq => hs _ (hf.2 hp) _ (hg.2 hq)) v).symm
  exact (X.commutes_packet (X.packetFields_adjointable j g) hu hc a ha x).symm

theorem spacelike_packets (hu : IsOpen U) (hv : IsOpen V)
    (hs : ∀ x ∈ U, ∀ y ∈ V, Last.square (x-y) < 0) {a b : TestPacket r}
    (ha : InRegion U a) (hb : InRegion V b) (x : X.borchers) :
    X.act a (X.act b x) = X.act b (X.act a x) :=
  X.commutes_packet (X.act_adjointable a) hv (X.spacelike_commutant hu hs ha) b hb x

end OperatorTheory.System
end TensorWightman.QFT
