module

public import TensorWightman.ForwardComparison
public import TensorWightman.ScalarComparison

@[expose] public section

/-!
# Recognition of an arbitrary time-first scalar analytic witness

The smaller tube imposes a condition on the first imaginary time.
Common complex translation recovers the entire difference tube.
-/

noncomputable section
open MeasureTheory Set Function Filter Topology
open scoped Real

namespace TensorWightman.QFT.Scalar.TimeFirst
open Profile Tube JointVacuum
open Forward (ComplexPoints afterFirst)

variable {n : ℕ} {W : Family} {G H : ComplexPoints n → ℂ}

/-- A single direction and compact support suffice. -/
def RayWitness (U : RawFamily) (n : ℕ) (G : ComplexPoints n → ℂ) (y : Events n) : Prop :=
  DifferentiableOn ℂ G (ForwardTube n) ∧
    ∀ f : Test n, HasCompactSupport ⇑f →
      Tendsto (fun s : ℝ => ∫ x : Events n,
        G (fun i μ => (x i μ : ℂ) + s * (y i μ : ℂ) * Complex.I) * f x)
        (𝓝[>] 0) (𝓝 (U n f))

theorem AnalyticWitness.ray {U : RawFamily} (h : AnalyticWitness U n G)
    {y : Events n} (hy : y ∈ ForwardDirections n) : RayWitness U n G y :=
  ⟨h.1,fun f _ => h.2.2 f y hy⟩

theorem RayWitness.weak_trace {U : RawFamily} {y : Events n} (h : RayWitness U n G y) :
    Forward.WeakTrace G y (U n) := by
  intro f hc
  simpa only [ray_point] using! h.2 f hc

theorem RayWitness.trace {y : Events n} (h : RayWitness (raw W) n G y) :
    Forward.Trace G y (toLast W n) := by
  intro f hc
  simpa only [read,raw] using! h.weak_trace f hc

theorem RayWitness.unique {U : RawFamily} {y : Events n} (h : RayWitness U n G y)
    (k : RayWitness U n H y) (hy : y ∈ ForwardDirections n) : EqOn G H (ForwardTube n) := by
  have hg := h.1
  have hh := k.1
  rw [forwardDirections_eq] at hy
  rw [forwardTube_eq] at hg hh ⊢
  exact h.weak_trace.unique k.weak_trace hy hg hh

theorem AnalyticWitness.unique {U : RawFamily} (h : AnalyticWitness U n G)
    (k : AnalyticWitness U n H) : EqOn G H (ForwardTube n) := by
  obtain ⟨y,hy⟩ := Forward.directions_nonempty (univ : Set (Fin n))
  rw [← forwardDirections_eq] at hy
  exact (h.ray hy).unique (k.ray hy) hy

theorem SpectralCondition.ray_iff (h : SpectralCondition W) {y : Events n}
    (hy : y ∈ ForwardDirections n) :
    RayWitness (raw W) n G y ↔ AnalyticWitness (raw W) n G := by
  refine ⟨fun e => ?_,fun g => g.ray hy⟩
  apply witness_of_extension
  have h0 := Forward.conserved_support ((spectrum_iff.mp h).spectrum n)
  rw [forwardDirections_eq] at hy
  exact ((h0.mono (subset_univ _)).extension_iff hy).mpr
    ⟨by rw [← forwardTube_eq]; exact e.1,e.trace⟩

theorem SpectralCondition.witness_iff (h : SpectralCondition W) :
    AnalyticWitness (raw W) n G ↔
      EqOn G (Forward.kernel (afterFirst n) (toLast W n)) (ForwardTube n) := by
  have e := (h.difference_tube n).restrict (subset_univ _)
  refine ⟨fun g => g.unique (witness_of_extension e),fun g => ?_⟩
  rw [forwardTube_eq] at g
  exact witness_of_extension (e.congr g.symm)

theorem SpectralCondition.continued_value (h : SpectralCondition W)
    (g : AnalyticWitness (raw W) n G) {z : ComplexPoints n} {u : Fin 4 → ℂ}
    (hu : Forward.shift z u ∈ ForwardTube n) :
    G (Forward.shift z u) = Forward.kernel (afterFirst n) (toLast W n) z := by
  rw [(h.witness_iff.mp g) hu]
  rw [forwardTube_eq] at hu
  have k := spectrum_iff.mp h
  exact Forward.kernel_shift (k.translations n) (tails_of_conserved (k.spectrum _))
    ((Forward.shift_domain _ _).mp (Forward.domain_anti (subset_univ _) hu)) u

end TensorWightman.QFT.Scalar.TimeFirst
