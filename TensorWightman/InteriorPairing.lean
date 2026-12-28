module

public import TensorWightman.HeightEstimates

@[expose] public section

/-!
# Uniform bounds for the smeared interior values

A fixed inward translation gives a common ray bound for every
base height of bounded norm. Taking its limit at interior heights
makes the bound independent of all cone margins. The interval of
heights may therefore approach the edge tangentially.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory Metric
open scoped Real

namespace TensorWightman.QFT.Forward
open Profile Tube JointVacuum
open Scalar.TimeFirst (chart transport Test)

variable {n : ℕ} {J : Set (Fin n)} {I : Type} {F : I → ComplexPoints n → ℂ}
    {G : ComplexPoints n → ℂ} {y v : RealPoints n}

def pairing (G : ComplexPoints n → ℂ) (f : Test n) (y : RealPoints n) :=
  ∫ x, G (point x y) * f x

theorem Regular.pairing_continuous (h : Regular J G) (f : Test n) (hy : y ∈ Directions J) :
    ContinuousAt (pairing G f) y := by
  obtain ⟨R,hR,hk⟩ := nhds_basis_closedBall.mem_iff.mp ((directions_open J).mem_nhds hy)
  obtain ⟨C,N,_,hb⟩ := h.growth _ (isCompact_closedBall y R) hk
  refine tendsto_integral_filter_of_dominated_convergence _
    ?_ ?_ ((Schwartz.weighted_integrable volume N f).const_mul C) ?_
  · filter_upwards [(directions_open J).eventually_mem hy] with v hv
    exact ((slice_continuous h.holomorphic.continuousOn hv).mul f.continuous).aestronglyMeasurable
  · filter_upwards [closedBall_mem_nhds y hR] with v hv
    exact ae_of_all _ (Schwartz.weighted_majorant (g := fun x => G (point x v))
      (fun x => hb x v hv) f)
  filter_upwards with x
  have hp : Continuous (point x) :=
    (point_continuous n).comp (continuous_const.prodMk continuous_id)
  exact ((h.holomorphic.continuousOn.continuousAt
    ((domain_open J).mem_nhds (point_mem x hy))).comp hp.continuousAt).mul_const _

lemma evaluate_lift (G : ComplexPoints n → ℂ) (f : Test n) (v y : RealPoints n) (t : ℝ) :
    evaluate (liftHeight G v) y f t = pairing G f (t • y + v) := by
  simp only [evaluate,pairing,liftHeight_apply]

theorem Regular.interior_limit (h : Regular J G) (f : Test n) (y : RealPoints n)
    (hv : v ∈ Directions J) :
    Tendsto (evaluate (liftHeight G v) y f) (𝓝[>] 0) (𝓝 (pairing G f v)) := by
  have ht : Tendsto (fun t : ℝ => t • y + v) (𝓝[>] 0) (𝓝 v) := by
    simpa [ContinuousWithinAt] using! ((continuous_id.smul (continuous_const (y := y))).add
      (continuous_const (y := v))).continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)
  exact ((h.pairing_continuous f hv).tendsto.comp ht).congr'
    (Eventually.of_forall fun t => (evaluate_lift _ _ _ _ t).symm)

def Heights (J : Set (Fin n)) (R : ℝ) := {y : RealPoints n // y ∈ Directions J ∧ ‖y‖ ≤ R}

theorem HeightBounds.bounded (h : HeightBounds J F) (ha : ∀ i, Regular J (F i))
    {R : ℝ} (hR : 0 ≤ R) (f : Test n) :
    ∃ B : ℝ, ∀ i, ∀ y ∈ Directions J, ‖y‖ ≤ R → ‖pairing (F i) f y‖ ≤ B := by
  obtain ⟨v,hv⟩ := directions_nonempty J
  let a : Heights J R → RealPoints n := fun y => y.val
  have hr := h.lifts hv (a := a) hR (fun y => y.property.2)
    (fun y j hj => (y.property.1 j hj).le)
  obtain ⟨B,_,hb⟩ := hr.bounded (fun p => (ha p.1).lift p.2.property.1) hv f
  refine ⟨B,fun i y hy hny => ?_⟩
  have ht := (ha i).interior_limit f v hy
  exact le_of_tendsto ht.norm (BoundaryPowers.small_heights.mono fun s hs =>
    hb (i,⟨y,hy,hny⟩) s hs.1 hs.2)

def alongMap (f : Test n) : RealPoints n →ₗ[ℝ] Test n where
  toFun y := along y f
  map_add' x y := by
    unfold along
    rw [← map_add]
    apply congrArg (transport n).symm
    apply SchwartzMap.ext
    intro z
    simp only [rate,LineDeriv.lineDerivOpCLM_apply,SchwartzMap.lineDerivOp_apply_eq_fderiv,add_apply,map_add,neg_add]
  map_smul' c y := by
    change along (c • y) f = c • along y f
    let R := (transport n).symm.toContinuousLinearMap.restrictScalars ℝ
    change R (rate _ _) = c • R (rate _ _)
    rw [← _root_.map_smul]
    apply congrArg R
    apply SchwartzMap.ext
    intro z
    simp only [rate,LineDeriv.lineDerivOpCLM_apply,SchwartzMap.lineDerivOp_apply_eq_fderiv,smul_apply,
      _root_.map_smul,← smul_neg]

theorem direction_bound (A : I → Test n →L[ℂ] ℂ) (ha : ∀ f, Schwartz.BoundedAt A f)
    (f : Test n) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i y, ‖A i (along y f)‖ ≤ C * ‖y‖ := by
  rcases isEmpty_or_nonempty I with hi|hi
  · exact ⟨0,le_rfl,fun i => isEmptyElim i⟩
  let : TopologicalSpace I := ⊥
  let : DiscreteTopology I := ⟨rfl⟩
  obtain ⟨B,hB⟩ := Schwartz.collect_family A ha
  let L := (B.restrictScalars ℝ).comp (LinearMap.toContinuousLinearMap (alongMap f))
  refine ⟨‖L‖,norm_nonneg _,fun i y => ?_⟩
  rw [← hB]
  exact ((B (along y f)).norm_coe_le_norm i).trans (L.le_opNorm y)

theorem HeightBounds.rates (h : HeightBounds J F) (ha : ∀ i, Regular J (F i))
    {R : ℝ} (hR : 0 ≤ R) (f : Test n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ y ∈ Directions J, ‖y‖ ≤ R →
      ∀ v, ‖pairing (F i) (along v f) y‖ ≤ C * ‖v‖ := by
  choose T hT using fun p : I × Heights J R => (ha p.1).density p.2.property.1
  have hb (g : Test n) : Schwartz.BoundedAt T g := by
    obtain ⟨C,hC⟩ := h.bounded ha hR g
    exact ⟨C,fun p => by rw [hT]; exact hC _ _ p.2.property.1 p.2.property.2⟩
  obtain ⟨C,hC,hb⟩ := direction_bound T hb f
  refine ⟨C,hC,fun i y hy hny v => ?_⟩
  have e := hb (i,⟨y,hy,hny⟩) v
  rw [hT] at e
  exact e

end TensorWightman.QFT.Forward
