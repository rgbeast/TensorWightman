module

public import TensorWightman

@[expose] public section

/-!
# Holomorphic input and limits

The analytic functions below are given on difference tubes, with
arbitrary values elsewhere. Locality is a weak boundary test.
-/

set_option autoImplicit false
noncomputable section
open TensorWightman.QFT Filter Topology
open EuclideanStates AnalyticData
open Fields (Index)
open ComponentData (Kernels TestPacket Balanced Staircase WeakThrough)

namespace AnalyticClient

variable {Tag : Type} {r : Tag → ℕ} {V : Windows (Index r)} {F : Family r}
    {S : ℕ → Family r}

example (h : Axioms F V) :
    ∃ X : OperatorTheory.System r, Represents F X.kernels ∧ X.domain = X.borchers ∧
      (∀ (a : TestPacket r) (x : X.domain), X.joint x a.labels a.test ∈ X.domain) ∧
      ∀ Y : OperatorTheory.System r, Y.Matches X.kernels →
        ∃! U : X.E ≃ₗᵢ[ℂ] Y.E, X.Intertwines Y U :=
  h.reconstruction

example {d : ℕ} (h : ∀ a, HolomorphicThrough (S a) d) (V : Windows (Index r)) :
    (∃ G : Family r, HolomorphicThrough G d ∧ InteriorLimit S atTop G d) ↔
      InteriorBounds S atTop d ∧ SampleLimits S atTop V (Balanced d) :=
  balanced_limits_iff h atTop V

example {A : ℕ → Kernels r} {D : Kernels r}
    (ha : ∀ a, RepresentsThrough (S a) (A a) 4) (h : RepresentsThrough F D 4)
    (V : Windows (Index r)) :
    WeakThrough A D 4 ↔ ShortRays S 4 ∧ SampleLimit S atTop F V (Balanced 4) :=
  weak_target_iff ha h V

/-- Here the k-th stage contains the functions through order k. -/
example (h : ∀ k, Truncation (S k) V k) :
    (Rays (padded S id) ∧ SampleLimits (padded S id) atTop V Staircase ∧
      FrequentSpatial (padded S id) atTop V) ↔
    ∃ X : OperatorTheory.System r, SystemLimit (padded S id) atTop X :=
  Stages.system_iff (b := id) h tendsto_id

end AnalyticClient
