module

public import TensorWightman.TimeFirstAxioms
public import TensorWightman.ForwardExtension

@[expose] public section

/-!
# Time-first scalar comparison, including the forward tube

This is a local mathematical specification in three spatial dimensions.
The comparison target and its pinned revision are documented in
SCALAR.md. We import no external reconstruction package.

The same literal family occurs in the distributional and analytic
conditions. The analytic witness is constructed from reduced spectral
support alone. A single polynomial exponent works for every compact
set of heights at a fixed order.
-/

noncomputable section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.Scalar.TimeFirst
open Profile Tube JointVacuum
open Forward (ComplexPoints Directions afterFirst)

variable {n : ℕ} {W : Family}

abbrev RawFamily := ∀ n : ℕ, Test n → ℂ

def bundle (U : RawFamily) (hl : ∀ n, IsLinearMap ℂ (U n))
    (ht : ∀ n, Continuous (U n)) : Family :=
  fun n => ⟨IsLinearMap.mk' _ (hl n),ht n⟩

def raw (W : Family) : RawFamily := fun n => W n

lemma raw_bundle (U : RawFamily) (hl : ∀ n, IsLinearMap ℂ (U n)) (ht : ∀ n, Continuous (U n)) :
    raw (bundle U hl ht) = U := rfl

def ReducedSupport (U : RawFamily) : Prop :=
  ∀ n, ∃ w : Test n → ℂ, Continuous w ∧ IsLinearMap ℂ w ∧
    (∀ f, U (n+1) f = w (diffReduction n f)) ∧
      ∀ φ : Test n, (∀ q, φ q ≠ 0 → ∃ k, q k ∉ Future) → w (fourier n φ) = 0

theorem reducedSupport_iff (W : Family) : ReducedSupport (raw W) ↔ SpectralCondition W := by
  constructor
  · intro h n
    obtain ⟨w,hc,hl,hr,hs⟩ := h n
    exact ⟨⟨IsLinearMap.mk' _ hl,hc⟩,hr,hs⟩
  intro h n
  obtain ⟨w,hr,hs⟩ := h n
  exact ⟨w,w.continuous,w.toLinearMap.isLinear,hr,hs⟩

def FutureOpen (x : Point) : Prop := 0 < x 0 ∧ square x < 0

def ForwardDirections (n : ℕ) : Set (Events n) :=
  {y | ∀ i, FutureOpen (Forward.step y i)}

def imaginaryStep (z : ComplexPoints n) (k : Fin n) : Point :=
  fun μ => (z k μ - (if h : k.val = 0 then 0 else z ⟨k.val-1,by omega⟩ μ)).im

def ForwardTube (n : ℕ) : Set (ComplexPoints n) :=
  {z | ∀ i, FutureOpen (imaginaryStep z i)}

lemma imaginaryStep_eq (z : ComplexPoints n) (k : Fin n) :
    imaginaryStep z k = Forward.step (Forward.imagPart z) k := by
  funext μ
  by_cases h : k.val = 0 <;> simp [imaginaryStep,Forward.step,Forward.imagPart,h]

theorem forwardDirections_eq (n : ℕ) : ForwardDirections n = Directions univ := by
  ext y
  simp only [Forward.directions_iff,mem_univ,forall_true_left]
  rfl

theorem forwardTube_eq (n : ℕ) : ForwardTube n = Forward.domain univ := by
  rw [Forward.domain,← forwardDirections_eq]
  ext z
  simp only [ForwardTube,mem_ofPred_eq,imaginaryStep_eq]
  rfl

/-- The public analytic statement, with the integration order and signs
written directly on the time-first Schwartz space. -/
def AnalyticWitness (U : RawFamily) (n : ℕ) (G : ComplexPoints n → ℂ) : Prop :=
  DifferentiableOn ℂ G (ForwardTube n) ∧
    (∀ K : Set (Events n), IsCompact K → K ⊆ ForwardDirections n →
      ∃ C : ℝ, ∃ N : ℕ, 0 < C ∧ ∀ x y : Events n, y ∈ K →
        ‖G (fun i μ => (x i μ : ℂ) + (y i μ : ℂ) * Complex.I)‖ ≤ C * (1 + ‖x‖)^N) ∧
    ∀ (f : Test n) (y : Events n), y ∈ ForwardDirections n →
      Tendsto (fun s : ℝ => ∫ x : Events n,
        G (fun i μ => (x i μ : ℂ) + s * (y i μ : ℂ) * Complex.I) * f x)
        (𝓝[>] 0) (𝓝 (U n f))

def ForwardAnalyticity (U : RawFamily) : Prop := ∀ n, ∃ G, AnalyticWitness U n G

lemma ray_point (x y : Events n) (s : ℝ) : Forward.point x (s • y) =
    fun i μ => (x i μ : ℂ) + s * (y i μ : ℂ) * Complex.I := by
  funext i μ
  change (x i μ : ℂ) + ((s * y i μ : ℝ) : ℂ) * Complex.I = _
  rw [Complex.ofReal_mul]

theorem witness_of_extension {G : ComplexPoints n → ℂ}
    (he : Forward.Extension univ (toLast W n) G) : AnalyticWitness (raw W) n G := by
  rw [AnalyticWitness,forwardTube_eq,forwardDirections_eq]
  refine ⟨he.holomorphic,?_,?_⟩
  · obtain ⟨N,hN⟩ := he.growth
    intro K hk hu
    obtain ⟨C,hC,hb⟩ := hN K hk hu
    exact ⟨C,N,hC,hb⟩
  intro f y hy
  have hb := he.boundary f y hy
  simpa only [read,ray_point,raw] using! hb

theorem SpectralCondition.difference_tube (h : SpectralCondition W) (n : ℕ) :
    Forward.Extension (afterFirst n) (toLast W n)
      (Forward.kernel (afterFirst n) (toLast W n)) :=
  Forward.difference_tube ((spectrum_iff.mp h).spectrum n)

theorem SpectralCondition.analyticity (h : SpectralCondition W) :
    ForwardAnalyticity (raw W) := by
  intro n
  exact ⟨_,witness_of_extension ((h.difference_tube n).restrict (subset_univ _))⟩

theorem ReducedSupport.analyticity {U : RawFamily} (h : ReducedSupport U)
    (hl : ∀ n, IsLinearMap ℂ (U n)) (ht : ∀ n, Continuous (U n)) :
    ForwardAnalyticity U :=
  ((reducedSupport_iff (bundle U hl ht)).mp h).analyticity

/-- The scalar distributional conditions together with the analytic one.
Linearity and continuity are bundled in `Family`. -/
structure WightmanConditions (W : Family) : Prop where
  toAxioms : Axioms W
  spectrum_condition : ForwardAnalyticity (raw W)

theorem wightman_iff (W : Family) : WightmanConditions W ↔ Axioms W :=
  ⟨fun h => h.toAxioms,fun h => ⟨h,h.spectral_support.analyticity⟩⟩

theorem wightman_components_iff (W : Family) :
    WightmanConditions W ↔ ComponentData.WightmanAxioms (components (toLast W)) :=
  (wightman_iff W).trans (components_iff W)

theorem wightman_rank_zero_iff (D : ComponentData.Kernels rank) :
    ComponentData.WightmanAxioms D ↔ WightmanConditions (toFirst (forget D)) :=
  (rank_zero_iff D).trans (wightman_iff _).symm

theorem wightman_realization_iff (W : Family) :
    WightmanConditions W ↔ ∃ X : OperatorTheory.System rank, X.Matches (components (toLast W)) :=
  (wightman_iff W).trans (realization_iff W)

end TensorWightman.QFT.Scalar.TimeFirst
