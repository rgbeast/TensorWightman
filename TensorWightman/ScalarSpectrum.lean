module

public import TensorWightman.ScalarUniqueness
public import TensorWightman.TubeReconstruction
public import TensorWightman.SupportCoordinates

@[expose] public section

/-!
# An analytic substitute for reduced spectral support

The additional estimate at infinity is explicit. The compact-height
polynomial estimate by itself is only used to control Schwartz smearing.
Translation invariance is kept as a separate assumption.
-/

noncomputable section
open MeasureTheory Set Function Filter Topology

namespace TensorWightman.QFT.Scalar.TimeFirst
open Profile Tube JointVacuum
open Forward (ComplexPoints)

variable {n : ℕ} {W : Family} {G : ComplexPoints n → ℂ}

def GrowthAtInfinity (G : ComplexPoints n → ℂ) : Prop :=
  ∀ y ∈ ForwardDirections n, ∃ C : ℝ, ∃ N M : ℕ, 0 < C ∧
    ∀ t : ℝ, 1 ≤ t → ∀ x : Events n,
      ‖G (fun i μ => (x i μ : ℂ) + t * (y i μ : ℂ) * Complex.I)‖ ≤ C * t^N * (1 + ‖x‖)^M

theorem infinity_iff : GrowthAtInfinity G ↔ Forward.Far univ G := by
  rw [GrowthAtInfinity,forwardDirections_eq]
  simp only [Forward.Far,Forward.FarBound,ray_point]

/-- In addition to the usual tube condition, require polynomial
growth as the imaginary part tends to infinity along each ray. -/
def TubeCondition (U : RawFamily) : Prop :=
  ∀ n, ∃ G : ComplexPoints n → ℂ, AnalyticWitness U n G ∧ GrowthAtInfinity G

theorem AnalyticWitness.tails (h : AnalyticWitness (raw W) n G)
    (hf : GrowthAtInfinity G) : TailSupport (toLast W n) := by
  rw [AnalyticWitness,forwardTube_eq,forwardDirections_eq] at h
  have hg : Forward.Regular univ G := ⟨h.1,h.2.1⟩
  apply Forward.Supported.tails ((infinity_iff.mp hf).supported hg ?_)
  intro y hy f
  unfold Forward.evaluate
  simpa only [ray_point,read,raw] using! h.2.2 f y hy

theorem SpectralCondition.tube (h : SpectralCondition W) : TubeCondition (raw W) := by
  intro n
  have h0 := Forward.full_support (tails_of_conserved ((spectrum_iff.mp h).spectrum n))
  exact ⟨_,witness_of_extension h0.extension,infinity_iff.mpr h0.far⟩

theorem spectral_tube_iff :
    SpectralCondition W ↔ TranslationInvariant W ∧ TubeCondition (raw W) := by
  refine ⟨fun h => ⟨h.translations,h.tube⟩,?_⟩
  rintro ⟨ht,ha⟩
  apply spectrum_iff.mpr
  intro n
  obtain ⟨G,hG,hf⟩ := ha (n+1)
  exact ⟨reduced _,byDifferences_iff.mpr ((translation_iff.mp ht) (n+1)).factor,
    coneSupport_iff.mp (hG.tails hf).reduced_support⟩

theorem reduced_tube_iff {U : RawFamily} (hl : ∀ n, IsLinearMap ℂ (U n)) (ht : ∀ n, Continuous (U n)) :
    ReducedSupport U ↔ TranslationInvariant (bundle U hl ht) ∧ TubeCondition U :=
  (reducedSupport_iff (bundle U hl ht)).trans spectral_tube_iff

/-- Distributional axioms with the spectrum stated by tube estimates. -/
structure TubeAxioms (W : Family) : Prop where
  normalized : Normalized W
  translation_invariant : TranslationInvariant W
  lorentz_covariant : LorentzCovariant W
  tube : TubeCondition (raw W)
  locally_commutative : Local W
  positive_definite : Positive W
  hermitian : Hermitian W
  cluster : Cluster W

theorem tube_axioms_iff (W : Family) : TubeAxioms W ↔ Axioms W := by
  constructor
  · intro h
    exact ⟨h.normalized,h.translation_invariant,h.lorentz_covariant,
      spectral_tube_iff.mpr ⟨h.translation_invariant,h.tube⟩,h.locally_commutative,
      h.positive_definite,h.hermitian,h.cluster⟩
  intro h
  exact ⟨h.normalized,h.translation_invariant,h.lorentz_covariant,h.spectral_support.tube,
    h.locally_commutative,h.positive_definite,h.hermitian,h.cluster⟩

theorem tube_rank_zero_iff (D : ComponentData.Kernels rank) :
    ComponentData.WightmanAxioms D ↔ TubeAxioms (toFirst (forget D)) :=
  (rank_zero_iff D).trans (tube_axioms_iff _).symm

theorem tube_realization_iff (W : Family) :
    TubeAxioms W ↔ ∃ X : OperatorTheory.System rank, X.Matches (components (toLast W)) :=
  (tube_axioms_iff W).trans (realization_iff W)

end TensorWightman.QFT.Scalar.TimeFirst
