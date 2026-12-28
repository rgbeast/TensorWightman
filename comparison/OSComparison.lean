module

public import Definitions
public import TensorWightman.ScalarComparison

/-!
# The actual OSReconstruction comparator record in three spatial dimensions

Optional comparison. Definitions.lean is the unmodified, Mathlib-only
verification/comparator/Definitions.lean of OSReconstruction, revision
cf0904e34a7c146a9f312f601e3707dca4a87697. It is fetched and hashed separately.
There is no import of the production proof and no use of a statement
placeholder. The E-to-R and R-to-E propositions below are explicit premises
when invoked. TensorWightman itself has no dependency on this file.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Function Topology
open scoped Real InnerProductSpace ComplexConjugate
open TensorWightman.QFT.Scalar.TimeFirst
open TensorWightman.QFT
namespace TensorWightman.OS.ScalarBridge

variable {n m : ℕ} {W : Family}
set_option maxHeartbeats 1400000

/-- The scalar comparison uses minus time and three positive signs. -/
theorem metric_square (p : Point) : OSReconstructionAudit.quadratic 3 p = square p := by
  simp [OSReconstructionAudit.quadratic,OSReconstructionAudit.metricSign,square,spaceSq,
    Fin.sum_univ_succ]
  ring

theorem closed_future : OSReconstructionAudit.momentumCone 3 = Future := by
  ext p
  simp only [OSReconstructionAudit.momentumCone,Future,mem_ofPred_eq,metric_square]

theorem direction (y : Events n) :
    OSReconstructionAudit.forwardDirections 3 n y ↔ y ∈ ForwardDirections n := by
  unfold OSReconstructionAudit.forwardDirections
  change _ ↔ ∀ i, FutureOpen (Forward.step y i)
  apply forall_congr'
  intro i
  dsimp only [OSReconstructionAudit.openForwardCone,FutureOpen]
  rw [metric_square]
  rfl

theorem literal : OSReconstructionAudit.forwardTube 3 n = ForwardTube n := by
  ext z
  change (∀ i, _) ↔ (∀ i, FutureOpen (imaginaryStep z i))
  apply forall_congr'
  intro i
  dsimp only [OSReconstructionAudit.openForwardCone,FutureOpen]
  rw [metric_square]
  unfold imaginaryStep
  by_cases h : i.val = 0 <;> simp [h]

theorem basepoint (f : Test (n+1)) (ξ : Events n) :
    OSReconstructionAudit.reduceBasepoint 3 n f ξ = diffReduction n f ξ := by
  rw [diffReduction_apply]
  unfold OSReconstructionAudit.reduceBasepoint
  congr 1
  funext a
  apply congrArg f
  funext k μ
  simp only [partialSums,Pi.add_apply,Finset.sum_apply]

theorem frequency (f : Test n) : OSReconstructionAudit.fourier 3 n f = fourier n f := by
  rfl

theorem spectrum (W : Family) :
    OSReconstructionAudit.spectralSupport 3 (raw W) ↔ SpectralCondition W := by
  rw [← reducedSupport_iff]
  unfold OSReconstructionAudit.spectralSupport ReducedSupport
  simp only [closed_future,frequency,basepoint]
  apply forall_congr'
  intro k
  apply exists_congr
  intro w
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ Iff.rfl))
  apply forall_congr'
  intro f
  constructor
  · rintro ⟨g,hg,he⟩
    exact he.trans (congrArg w (SchwartzMap.ext hg))
  · intro e
    exact ⟨_,fun _ => rfl,e⟩

theorem analytic (W : Family) :
    OSReconstructionAudit.forwardAnalyticity 3 (raw W) ↔ ForwardAnalyticity (raw W) := by
  unfold OSReconstructionAudit.forwardAnalyticity ForwardAnalyticity AnalyticWitness
  simp only [literal,direction]
  rfl


theorem product_iff (f : Test n) (g : Test m) (h : Test (n+m)) :
    OSReconstructionAudit.tensorRelation f g h ↔ h = tensorProduct f g := by
  constructor
  · intro he
    exact SchwartzMap.ext fun x => (he x).trans (tensor_apply f g x).symm
  · rintro rfl
    exact tensor_apply f g

theorem starred_iff (f : Test n) (g : Test m) (h : Test (n+m)) :
    OSReconstructionAudit.conjugateTensorRelation f g h ↔ h = conjTensorProduct f g := by
  constructor
  · intro he
    exact SchwartzMap.ext fun x => (he x).trans (conj_tensor_apply f g x).symm
  · rintro rfl
    exact conj_tensor_apply f g

theorem positive (W : Family) :
    OSReconstructionAudit.positiveDefinite 3 (raw W) ↔ Positive W := by
  constructor
  · intro h F
    exact h ⟨F.tests,F.bound,F.above⟩ (fun i j => conjTensorProduct (F.tests i) (F.tests j))
      (fun i j => (starred_iff _ _ _).mpr rfl)
  · intro h F H hH
    have e (n m : ℕ) : H n m = conjTensorProduct (F.funcs n) (F.funcs m) :=
      (starred_iff _ _ _).mp (hH n m)
    simp_rw [e]
    exact h ⟨F.funcs,F.bound,F.bound_spec⟩

theorem cluster (W : Family) :
    OSReconstructionAudit.clusterProperty 3 (raw W) ↔ Cluster W := by
  constructor
  · intro h n m f g ε hε
    obtain ⟨R,hR,hr⟩ := h n m f g ε hε
    exact ⟨R,hR,fun a ha hsq u hu => hr a ha hsq u hu _ ((product_iff _ _ _).mpr rfl)⟩
  · intro h n m f g ε hε
    obtain ⟨R,hR,hr⟩ := h n m f g ε hε
    refine ⟨R,hR,?_⟩
    intro a ha hsq u hu v hv
    rw [(product_iff _ _ _).mp hv]
    exact hr a ha hsq u hu

theorem lorentz (W : Family) :
    OSReconstructionAudit.lorentzCovariant 3 (raw W) ↔ LorentzCovariant W := by
  constructor
  · exact fun h n A hA => h n ⟨A,hA⟩
  · exact fun h n L => h n L.val L.property

theorem locality (W : Family) :
    OSReconstructionAudit.adjacentLocality 3 (raw W) ↔ Local W := by
  unfold OSReconstructionAudit.adjacentLocality Local SwapAt
  simp only [metric_square]
  rfl


/-- Bundle the comparator's functions as continuous linear maps. -/
def packed (Z : OSReconstructionAudit.Wightman 3) : Family :=
  bundle Z.W Z.linear Z.tempered

theorem of_comparator (Z : OSReconstructionAudit.Wightman 3) :
    WightmanConditions (packed Z) :=
  ⟨⟨Z.normalized,Z.translation_invariant,(lorentz _).mp Z.lorentz_covariant,
      (spectrum _).mp Z.spectral_support,(locality _).mp Z.locally_commutative,
      (positive _).mp Z.positive_definite,Z.hermitian,(cluster _).mp Z.cluster⟩,
    (analytic _).mp Z.spectrum_condition⟩

/-- This direction obtains the comparator's analytic field from support. -/
def to_comparator (h : Axioms W) : OSReconstructionAudit.Wightman 3 where
  W := raw W
  linear := fun n => (W n).toLinearMap.isLinear
  tempered := fun n => (W n).continuous
  normalized := h.normalized
  translation_invariant := h.translation_invariant
  lorentz_covariant := (lorentz _).mpr h.lorentz_covariant
  spectrum_condition := (analytic _).mpr h.spectral_support.analyticity
  spectral_support := (spectrum _).mpr h.spectral_support
  locally_commutative := (locality _).mpr h.locally_commutative
  positive_definite := (positive _).mpr h.positive_definite
  hermitian := h.hermitian
  cluster := (cluster _).mpr h.cluster

/-- An equivalence of records, preserving all values of the untwisted
time-first distribution family in both directions. -/
def equiv : OSReconstructionAudit.Wightman 3 ≃ {W : Family // Axioms W} where
  toFun Z := ⟨packed Z,(of_comparator Z).toAxioms⟩
  invFun v := to_comparator v.property
  left_inv Z := by cases Z; rfl
  right_inv v := by
    apply Subtype.ext
    funext n
    exact ContinuousLinearMap.ext fun _ => rfl

theorem equiv_values (Z : OSReconstructionAudit.Wightman 3) :
    raw (equiv Z).val = Z.W := rfl

theorem inverse_values (v : {W : Family // Axioms W}) :
    (equiv.symm v).W = raw v.val := rfl

def hierarchy (Z : OSReconstructionAudit.Wightman 3) : ComponentData.Kernels Scalar.rank :=
  Scalar.components (toLast (packed Z))

theorem distributions (Z : OSReconstructionAudit.Wightman 3) :
    ComponentData.WightmanAxioms (hierarchy Z) :=
  (wightman_components_iff _).mp (of_comparator Z)

theorem operators (Z : OSReconstructionAudit.Wightman 3) :
    ∃ X : OperatorTheory.System Scalar.rank, X.Matches (hierarchy Z) :=
  (wightman_realization_iff _).mp (of_comparator Z)

/-- Every admissible one-species rank-zero hierarchy is realized
literally as the pullback of a comparator record. -/
theorem exact_range (D : ComponentData.Kernels Scalar.rank) :
    ComponentData.WightmanAxioms D ↔ ∃ Z : OSReconstructionAudit.Wightman 3,
      @hierarchy Z = @D := by
  constructor
  · intro h
    let Z := to_comparator ((rank_zero_iff D).mp h)
    refine ⟨Z,?_⟩
    have he : packed Z = toFirst (Scalar.forget D) := by
      funext n
      exact ContinuousLinearMap.ext (fun _ => rfl)
    unfold hierarchy
    simp only [he,toLast_toFirst,Scalar.components_forget]
  · rintro ⟨Z,e⟩
    subst D
    exact distributions Z


/-- Conditional composition with the published forward comparator statement.
No scalar OS proof is postulated as an axiom of this file. -/
theorem forward (p : OSReconstructionAudit.EToR 3)
    (A : OSReconstructionAudit.OS 3) (g : OSReconstructionAudit.arityLinearGrowth A) :
    ∃ Z : OSReconstructionAudit.Wightman 3, OSReconstructionAudit.wickPair A.S Z.W ∧
      ComponentData.WightmanAxioms (hierarchy Z) ∧
      ∃ X : OperatorTheory.System Scalar.rank, X.Matches (hierarchy Z) := by
  obtain ⟨Z,hZ⟩ := p A g
  exact ⟨Z,hZ,distributions Z,operators Z⟩

/-- In the OS II comparison, uniqueness is for the original family of
distributions with the specified Wick pairing. -/
theorem forward_osii (p : OSReconstructionAudit.EToROSII 3)
    (A : OSReconstructionAudit.OS 3) (g : OSReconstructionAudit.originalGrowth A) :
    ∃ Z : OSReconstructionAudit.Wightman 3, OSReconstructionAudit.wickPair A.S Z.W ∧
      OSReconstructionAudit.outputGrowth 3 Z.W ∧
      (∀ V : OSReconstructionAudit.Family 3, OSReconstructionAudit.wickPair A.S V → V = Z.W) ∧
      ∃ X : OperatorTheory.System Scalar.rank, X.Matches (hierarchy Z) := by
  obtain ⟨Z,hZ,hu,hv⟩ := p A g
  exact ⟨Z,hZ,hu,hv,operators Z⟩

/-- Conditional composition with the reverse comparator statement. -/
theorem reverse (p : OSReconstructionAudit.RToE 3) (D : ComponentData.Kernels Scalar.rank)
    (h : ComponentData.WightmanAxioms D) :
    ∃ (Z : OSReconstructionAudit.Wightman 3) (A : OSReconstructionAudit.OS 3),
      @hierarchy Z = @D ∧ A.S = OSReconstructionAudit.constructSchwinger Z ∧
      OSReconstructionAudit.wickPair A.S Z.W := by
  obtain ⟨Z,e⟩ := (exact_range D).mp h
  obtain ⟨A,hA⟩ := p Z
  exact ⟨Z,A,e,hA⟩

#print axioms metric_square
#print axioms direction
#print axioms literal
#print axioms basepoint
#print axioms frequency
#print axioms spectrum
#print axioms analytic
#print axioms positive
#print axioms cluster
#print axioms lorentz
#print axioms locality
#print axioms of_comparator
#print axioms to_comparator
#print axioms equiv
#print axioms equiv_values
#print axioms inverse_values
#print axioms distributions
#print axioms operators
#print axioms exact_range
#print axioms forward
#print axioms forward_osii
#print axioms reverse


end TensorWightman.OS.ScalarBridge
