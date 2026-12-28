module

public import TensorWightman

@[expose] public section

/-!
# Finite information in rational windows

Degree two covers all orders through four. These examples only
assume truncated data. The last one lets the cutoffs grow.
-/

set_option autoImplicit false
noncomputable section
open TensorWightman.QFT Filter Topology
open ComponentData EuclideanStates Reconstruction
open Fields (Index)

namespace FiniteClient

variable {Tag : Type} {r : Tag → ℕ} {A : ℕ → Kernels r}

example (h : ∀ k, Truncated (A k) 4) (V : Windows (Index r)) :
    (DiagonalThrough A 2 ∧ EntryLimits A atTop V (Balanced 4)) ↔
      ∃ D : Kernels r, WeakThrough A D 4 :=
  balanced_recovery_iff (d := 2) h V

/-- The reference event may be kept fixed in every nonempty left window. -/
example (h : ∀ k, Truncated (A k) 4) {V : Windows (Index r)} (a : Reference V) :
    (DiagonalThrough A 2 ∧ FixedLimits A atTop a (Balanced 4)) ↔
      ∃ D : Kernels r, WeakThrough A D 4 :=
  fixed_balanced_iff (d := 2) h a

/-- There is one finite rational estimator for all data under the same cap. -/
example (B : ComponentList r → ℝ) (V : Windows (Index r)) (p : TestPacket r)
    (hp : p.size ≤ 4) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Probe (Reading V (Balanced 4)), ∀ D : Kernels r, Capped D 2 B →
      ∀ (g : Reading V (Balanced 4) → ℂ) (η : ℝ),
        (∀ s ∈ q.1, dist (reading D s) (g s) ≤ η) →
        dist (packetEval D p) (evaluateProbe q g) < ε + amplification q * η :=
  robust_estimate (d := 2) B V p hp hε

example (B : ComponentList r → ℝ) (V : Windows (Index r)) (s : Finset (TestPacket r))
    (hs : ∀ p ∈ s, p.size ≤ 4) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Finset (Reading V (Balanced 4)), ∃ δ : ℝ, 0 < δ ∧
      ∀ D E : Kernels r, Capped D 2 B → Capped E 2 B →
      (∀ x ∈ t, dist (reading D x) (reading E x) ≤ δ) →
      ∀ p ∈ s, dist (packetEval D p) (packetEval E p) < ε :=
  finite_control_many (d := 2) B V s hs hε

/-- The k-th input need only be available through order k. -/
example (h : ∀ k, Truncated (A k) k) (V : Windows (Index r)) :
    (DiagonalBounds A ∧ EntryLimits A atTop V Staircase) ↔
      ∃! D : Kernels r, Kinematics D ∧ WeakLimit A atTop D := by
  apply growing_sequence_iff
  intro d
  exact (eventually_ge_atTop d).mono fun k hk => (h k).mono hk

end FiniteClient
