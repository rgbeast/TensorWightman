module

public import TensorWightman

@[expose] public section

/-!
# Can prescribed scalar data come from a quantum field theory?

The starting objects are scalar clauses or raw complex readings.
There is no candidate distribution in a finite trial.
-/

set_option autoImplicit false
noncomputable section
open Filter Set Topology
open TensorWightman TensorWightman.QFT
open ComponentData JointVacuum EuclideanStates Constraints
open ComponentData.FiniteTests
open Fields (Index)
open OperatorTheory (System)

namespace ExistenceClient

variable {Tag : Type} {r : Tag → ℕ} {V : Windows (Index r)}
    {g : Reading V Staircase → ℂ} {P : Set (FiniteTests.Test r)} {b : ℝ}

example : Consistent P ↔ ∃ X : System r, Models (packetEval X.kernels) P :=
  consistent_system_iff P

example [Countable Tag] :
    ∃ Q ⊆ P, Q.Countable ∧
      (RationalChecks Q ↔ ∃ X : System r, Models (packetEval X.kernels) P) :=
  rational_system_iff P

example [Countable Tag] (hb : 0 < b) :
    ∃ Q ⊆ Below r b ∪ P, Q.Countable ∧
      ((∃ B : Envelope r, Constraints.Sequence (radius B) (Checks B Q)) ↔
        ∃ D : Kernels r, MassBound D b ∧ Models (packetEval D) P) :=
  rational_gap_iff hb P

example [Countable Tag] :
    RationalChecks (Exact g) ↔ ∃! D : Kernels r, WightmanAxioms D ∧ reading D = g :=
  balanced_origin g

example (h : Consistent (Exact g)) :
    ∃ F : AnalyticData.Family r, AnalyticData.Axioms F V ∧ Interpolates F g ∧
      ∀ H : AnalyticData.Family r, (∀ d, AnalyticData.HolomorphicThrough H d) →
        Interpolates H g → ∀ d, AnalyticData.AgreeThrough F H d :=
  continuation h staircase_covers

example (h : Consistent (Exact g)) :
    ∃ X : System r, reading X.kernels = g ∧ X.domain = X.borchers ∧
      (∀ (a : TestPacket r) (x : X.domain), X.joint x a.labels a.test ∈ X.domain) ∧
      ∀ Y : System r, reading Y.kernels = g →
        ∃! U : X.E ≃ₗᵢ[ℂ] Y.E, X.Intertwines Y U :=
  FiniteTests.reconstruction h staircase_covers

/-- The inadmissible request that the empty product be zero. -/
def impossible (r : Tag → ℕ) : Set (FiniteTests.Test r) :=
  {Clause.zero (.atom (vacuum r))}

example (B : Envelope r) :
    ∃ s : Finset (Checks B (impossible r)), ∃ ε : ℝ, 0 < ε ∧
      ∀ a : ↥(unknowns s) → ℂ, (∀ x, ‖a x‖ ≤ radius B x.val) →
        ∃ c ∈ s, ε ≤ c.val.error (fill _ a) := by
  apply finite_failure
  intro h
  obtain ⟨D,_,hk,hp⟩ := (checks_iff _ _).mp h
  have he : D Fin.elim0 (product 0) = 0 :=
    Clause.zero_iff.mp (hp _ (mem_singleton _))
  exact one_ne_zero ((hk.normalized _).symm.trans he)

end ExistenceClient
