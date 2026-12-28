module

public import TensorWightman

@[expose] public section

/-!
# One real scalar in time-first coordinates

All definitions used here are local to this library. Positive-time
conventions can be compared with other projects at the statement level.
-/

set_option autoImplicit false
noncomputable section
open TensorWightman.QFT
open Scalar Scalar.TimeFirst

namespace ScalarClient

example (D : ComponentData.Kernels rank) :
    ComponentData.WightmanAxioms D ↔ WightmanConditions (toFirst (forget D)) :=
  wightman_rank_zero_iff D

example (W : Scalar.TimeFirst.Family) :
    WightmanConditions W ↔ ∃ X : OperatorTheory.System rank, X.Matches (components (toLast W)) :=
  wightman_realization_iff W

example (U : RawFamily) (hl : ∀ n, IsLinearMap ℂ (U n)) (ht : ∀ n, Continuous (U n))
    (h : ReducedSupport U) : ForwardAnalyticity U :=
  h.analyticity hl ht

example (U : RawFamily) (hl : ∀ n, IsLinearMap ℂ (U n)) (ht : ∀ n, Continuous (U n)) :
    ReducedSupport U ↔ TranslationInvariant (bundle U hl ht) ∧ TubeCondition U :=
  reduced_tube_iff hl ht

example {n : ℕ} {U : RawFamily} {G H : Forward.ComplexPoints n → ℂ}
    (h : AnalyticWitness U n G) (k : AnalyticWitness U n H) :
    Set.EqOn G H (ForwardTube n) := h.unique k

end ScalarClient
