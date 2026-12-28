module

public import TensorWightman.RationalTrials

@[expose] public section

/-!
# Existence from an increasing sequence of rational finite tests

The countable reduction of extra constraints can be chosen before the
envelope or the cluster schedule. The gapped version uses fixed low-energy
equations and does not require a cluster schedule at all.
-/

noncomputable section
open Function Filter Set Topology
open scoped Real ComplexConjugate Classical

namespace TensorWightman.QFT.Constraints

variable {X : Type} {P : Set (Clause X)} {B : X → ℝ}

def Sequence (B : X → ℝ) (P : Set (Clause X)) : Prop :=
  ∃ s : ℕ → Finset P, Monotone s ∧ Tendsto s atTop atTop ∧ ∀ k, RationalTrial B (s k) k

theorem sequence_iff (hp : P.Countable) (hb : ∀ x, 0 ≤ B x) :
    Sequence B P ↔ Feasible B P := by
  constructor
  · rintro ⟨s,_,hs,he⟩
    exact (rational_iff hb hs).mp he
  intro h
  obtain ⟨s,hm,hs⟩ := exhaustion hp
  exact ⟨s,hm,hs,(rational_iff hb hs).mpr h⟩

theorem finite_failure (h : ¬Feasible B P) :
    ∃ s : Finset P, ∃ ε : ℝ, 0 < ε ∧ ∀ a : ↥(unknowns s) → ℂ,
      (∀ x, ‖a x‖ ≤ B x.val) → ∃ c ∈ s, ε ≤ c.val.error (fill _ a) := by
  unfold Feasible at h
  push Not at h
  exact h

end TensorWightman.QFT.Constraints

namespace TensorWightman.QFT.ComponentData.FiniteTests
open Profile Tube Reconstruction JointVacuum Constraints Testing

variable {Tag : Type} {r : Tag → ℕ} {D : Kernels r} {P : Set (Test r)} {b : ℝ}

theorem radius_nonnegative (B : Envelope r) (p : TestPacket r) : 0 ≤ radius B p :=
  (B p.labels).nonnegative p.test

def RationalChecks (P : Set (Test r)) : Prop :=
  ∃ (B : Envelope r) (K : Schedule r),
    Constraints.Sequence (radius B) (Checks B (Clusters K ∪ P))

theorem rational_checks_iff [Countable Tag] (hp : P.Countable) :
    RationalChecks P ↔ Consistent P := by
  refine exists_congr fun B => exists_congr fun K => ?_
  exact sequence_iff (countable B K hp) (radius_nonnegative B)

theorem rational_reduction [Countable Tag] (P : Set (Test r)) :
    ∃ Q ⊆ P, Q.Countable ∧ (∀ D : Kernels r, Models (packetEval D) Q ↔ Models (packetEval D) P) ∧
      (RationalChecks Q ↔ Consistent P) := by
  obtain ⟨Q,hq,hc,he⟩ := countable_reduction P
  refine ⟨Q,hq,hc,he,?_⟩
  rw [rational_checks_iff hc,consistent_iff,consistent_iff]
  exact exists_congr fun D => and_congr_right fun _ => he D

theorem rational_system_iff [Countable Tag] (P : Set (Test r)) :
    ∃ Q ⊆ P, Q.Countable ∧ (RationalChecks Q ↔
      ∃ X : OperatorTheory.System r, Models (packetEval X.kernels) P) := by
  obtain ⟨Q,hq,hc,_,he⟩ := rational_reduction P
  exact ⟨Q,hq,hc,he.trans (consistent_system_iff P)⟩

/-- The test expression has degree at most two in the unknown values. -/
def low (l : ComponentList r) (f : Last.Bochner.Test) : Test r :=
  equals (.atom (cutoff l l f)) (.mul (.scalar (f 0)) (vacuumSquare l))

def Below (r : Tag → ℕ) (b : ℝ) : Set (Test r) :=
  {c | ∃ p : ListsOfBumps r, ∃ f : Last.Bochner.Test, HasCompactSupport ⇑f ∧
    tsupport f ⊆ Last.below b ∧ c = low (unpack p) f}

theorem below_iff (D : Kernels r) (b : ℝ) :
    Models (packetEval D) (Below r b) ↔ Isolation D b := by
  constructor
  · intro h p f hf hs
    have he := h _ ⟨p,f,hf,hs,rfl⟩
    rw [low,equals_iff] at he
    exact he
  rintro h _ ⟨p,f,hf,hs,rfl⟩
  rw [low,equals_iff]
  exact h p f hf hs

theorem gapped_checks (hb : 0 < b) (B : Envelope r) (P : Set (Test r)) :
    Feasible (radius B) (Checks B (Below r b ∪ P)) ↔
      ∃ D : Kernels r, Bounded D B ∧ MassBound D b ∧ Models (packetEval D) P := by
  rw [checks_iff]
  refine exists_congr fun D => and_congr_right fun _ => ?_
  rw [models_union,below_iff,← and_assoc,gapped_iff hb]
  rfl

theorem gapped_existence (hb : 0 < b) (P : Set (Test r)) :
    (∃ B : Envelope r, Feasible (radius B) (Checks B (Below r b ∪ P))) ↔
      ∃ D : Kernels r, MassBound D b ∧ Models (packetEval D) P := by
  constructor
  · rintro ⟨B,h⟩
    obtain ⟨D,_,hd,he⟩ := (gapped_checks hb B P).mp h
    exact ⟨D,hd,he⟩
  rintro ⟨D,h,he⟩
  obtain ⟨B,hB⟩ := envelope D
  exact ⟨B,(gapped_checks hb B P).mpr ⟨D,hB,h,he⟩⟩

theorem rational_gap_iff [Countable Tag] (hb : 0 < b) (P : Set (Test r)) :
    ∃ Q ⊆ Below r b ∪ P, Q.Countable ∧
      ((∃ B : Envelope r, Constraints.Sequence (radius B) (Checks B Q)) ↔
        ∃ D : Kernels r, MassBound D b ∧ Models (packetEval D) P) := by
  obtain ⟨Q,hq,hc,he⟩ := countable_reduction (Below r b ∪ P)
  refine ⟨Q,hq,hc,?_⟩
  rw [← gapped_existence hb P]
  refine exists_congr fun B => ?_
  rw [sequence_iff (checks_countable B hc) (radius_nonnegative B),checks_iff,checks_iff]
  exact exists_congr fun D => and_congr_right fun _ => and_congr_right fun _ => he D

end TensorWightman.QFT.ComponentData.FiniteTests
