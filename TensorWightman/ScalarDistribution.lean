module

public import TensorWightman.ScalarSymmetry
public import TensorWightman.BasepointIntegral
public import TensorWightman.PointwiseSupport

@[expose] public section

/-!
# Distributional scalar axioms with difference variables

The spectral condition includes basepoint integration, so common
translation invariance follows. We give an equivalence, in the Fourier
and coordinate conventions of this library, with the six tensor axioms
at rank zero and with operator realization.
-/

noncomputable section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.Scalar
open Profile Tube Reconstruction JointVacuum ComponentData

variable {W : Family} {n : ℕ}

def AdjacentLocal (W : Family) : Prop :=
  ∀ {n : ℕ} (k : Fin (n+1)) (F : JointTest (n+2)),
    (∀ x, F x ≠ 0 → x ∈ spacelike k) → W (n+2) F = W (n+2) (permute (adjacent k) F)

theorem local_iff : Local W ↔ AdjacentLocal W := by
  constructor
  · intro h n k
    exact (swap_iff k _ _).mp (h k)
  intro h n k
  exact (swap_iff k _ _).mpr (h k)

/-- The second test is characterized by the fibre integral, without
building a choice of cutoff into the definition of the axiom. -/
def ByDifferences (T : Functional (n+1)) (w : Functional n) : Prop :=
  ∀ (F : JointTest (n+1)) (G : JointTest n),
    (∀ ξ, G ξ = ∫ a, F (path a ξ)) → T F = w G

theorem byDifferences_iff {T : Functional (n+1)} {w : Functional n} :
    ByDifferences T w ↔ ∀ F, T F = w (reduce n F) := by
  constructor
  · exact fun h F => h F _ (reduce_integral F)
  intro h F G he
  have hg : G = reduce n F := SchwartzMap.ext fun ξ => (he ξ).trans (reduce_integral F ξ).symm
  rw [hg,h]

def ReducedSpectrum (W : Family) : Prop :=
  ∀ n, ∃ w : Functional n, ByDifferences (W (n+1)) w ∧
    ∀ F : RawTest n, (∀ p ∈ causal n, F p = 0) → w (toPosition n F) = 0

theorem ReducedSpectrum.translations (h : ReducedSpectrum W) : Translations W := by
  intro n a F
  cases n with
  | zero =>
    apply congrArg (W 0)
    exact SchwartzMap.ext fun x => congrArg F (Subsingleton.elim _ _)
  | succ n =>
    obtain ⟨w,hw,_⟩ := h n
    rw [byDifferences_iff.mp hw,byDifferences_iff.mp hw,reduce_translate]

theorem ReducedSpectrum.spectrum (h : ReducedSpectrum W) : Spectrum W := by
  intro n
  cases n with
  | zero =>
    intro F _ hz
    have he : F = 0 := SchwartzMap.ext fun p =>
      (hz p ⟨Finset.sum_of_isEmpty _,fun i => Fin.elim0 i⟩).eq_of_nhds
    rw [he,map_zero]
  | succ n =>
    obtain ⟨w,hw,hs⟩ := h n
    exact (coneSupport_iff.mpr hs).conserved (byDifferences_iff.mp hw)

theorem reducedSpectrum_iff : ReducedSpectrum W ↔ Translations W ∧ Spectrum W := by
  refine ⟨fun h => ⟨h.translations,h.spectrum⟩,?_⟩
  rintro ⟨ht,hs⟩ n
  exact ⟨reduced _,byDifferences_iff.mpr (ht (n+1)).factor,
    coneSupport_iff.mp ((ht (n+1)).conserved_iff.mp (hs (n+1)))⟩

theorem ReducedSpectrum.unique (h : ReducedSpectrum W) (n : ℕ) :
    ∃! w : Functional n, ByDifferences (W (n+1)) w ∧
      ∀ F : RawTest n, (∀ p ∈ causal n, F p = 0) → w (toPosition n F) = 0 := by
  obtain ⟨w,hw,hs⟩ := h n
  refine ⟨w,⟨hw,hs⟩,fun v hv => ?_⟩
  exact (reduced_unique (byDifferences_iff.mp hv.1)).symm.trans
    (reduced_unique (byDifferences_iff.mp hw))

structure Distributional (W : Family) : Prop where
  normalized : ∀ F : JointTest 0, W 0 F = F 0
  positive : Positive W
  hermitian : Hermitian W
  lorentz : LorentzInvariant W
  local_commutativity : AdjacentLocal W
  spectrum : ReducedSpectrum W
  cluster : Spatial W

theorem distributional_iff (W : Family) : Distributional W ↔ Axioms W := by
  constructor
  · intro h
    exact of_spatial (kinematics_of h.normalized h.positive h.hermitian h.spectrum.translations
      h.lorentz (local_iff.mpr h.local_commutativity) h.spectrum.spectrum) h.cluster
  intro h
  obtain ⟨ht,hl⟩ := affine_iff.mp h.covariance
  exact ⟨h.normalized,h.positive_definite,h.hermitian,hl,local_iff.mp h.locality,
    reducedSpectrum_iff.mpr ⟨ht,h.spectrum⟩,h.spatial⟩

theorem distributional_components (W : Family) :
    Distributional W ↔ WightmanAxioms (components W) :=
  (distributional_iff W).trans (axioms_iff W)

theorem distributional_realization (W : Family) :
    Distributional W ↔ ∃ X : OperatorTheory.System rank, X.Matches (components W) :=
  (distributional_iff W).trans (realization_iff W)

end TensorWightman.QFT.Scalar
