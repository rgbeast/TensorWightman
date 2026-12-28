module

public import TensorWightman.LocalSpectrum

@[expose] public section

/-!
# Compactly supported smearing of a holomorphic parameter

Joint continuity and holomorphy in one variable suffice. Cauchy's
estimate on a smaller disk supplies an integrable derivative bound.
-/

noncomputable section
open Set Function Filter Topology Metric MeasureTheory
open scoped Real

namespace TensorWightman.QFT.Forward

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X}
    {U : Set ℂ} {F : ℂ → X → ℂ} {φ : X → ℂ}

lemma derivative_measurable (ho : IsOpen U)
    (hc : ∀ z ∈ U, Continuous (F z)) (hd : ∀ x, DifferentiableOn ℂ (fun z => F z x) U)
    {z : ℂ} (hz : z ∈ U) :
    AEStronglyMeasurable (fun x => deriv (fun w => F w x) z) μ := by
  classical
  let G (w : ℂ) (x : X) := if w ∈ U then slope (fun u => F u x) z w else 0
  apply aestronglyMeasurable_of_tendsto_ae (f := G) (𝓝[≠] z)
  · intro w
    by_cases hw : w ∈ U
    · simp only [G,ite_eq_left hw,slope_def_module]
      exact ((hc w hw).sub (hc z hz)).aestronglyMeasurable.const_smul (w-z)⁻¹
    simp only [G,ite_eq_right hw]
    exact aestronglyMeasurable_const
  filter_upwards with x
  have ht := hasDerivAt_iff_tendsto_slope.mp
    ((hd x).differentiableAt (ho.mem_nhds hz)).hasDerivAt
  exact ht.congr' (((ho.eventually_mem hz).filter_mono nhdsWithin_le_nhds).mono
    fun _ hw => (ite_eq_left hw).symm)

theorem holomorphic_integral (μ : Measure X)
    (ho : IsOpen U) (hc : ∀ z ∈ U, Continuous (F z))
    (hd : ∀ x, DifferentiableOn ℂ (fun z => F z x) U)
    (hb : ∀ K : Set ℂ, IsCompact K → K ⊆ U → ∃ b : X → ℝ, Integrable b μ ∧
      ∀ w ∈ K, ∀ x, ‖F w x‖ ≤ b x) :
    DifferentiableOn ℂ (fun z => ∫ x, F z x ∂μ) U := by
  intro z hz
  obtain ⟨R,hR,hk⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz)
  obtain ⟨b,hi,he⟩ := hb _ (isCompact_closedBall z R) hk
  let H (w : ℂ) (x : X) := deriv (fun u => F u x) w
  have hf := hi.mono' (hc z hz).aestronglyMeasurable
    (ae_of_all _ (he z (mem_closedBall_self hR.le)))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := H)
    (Metric.ball_mem_nhds z (half_pos hR)) ?_ hf (derivative_measurable ho hc hd hz) ?_
    (hi.div_const (R/2)) ?_).2.differentiableAt.differentiableWithinAt
  · filter_upwards [ho.eventually_mem hz] with w hw
    exact (hc w hw).aestronglyMeasurable
  · filter_upwards with x
    intro w hw
    have hw' := mem_ball.mp hw
    have ha : closedBall w (R/2) ⊆ closedBall z R := closedBall_subset_closedBall' (by linarith)
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hR)
      ((hd x).diffContOnCl_ball (ha.trans hk)) fun u hu => he u (ha (sphere_subset_closedBall hu)) x
  filter_upwards with x
  intro w hw
  have hw' : w ∈ U := hk (mem_closedBall.mpr ((mem_ball.mp hw).le.trans (half_le_self hR.le)))
  exact ((hd x).differentiableAt (ho.mem_nhds hw')).hasDerivAt

theorem holomorphic_smearing (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (ho : IsOpen U) (hc : ContinuousOn (uncurry F) (U ×ˢ univ))
    (hd : ∀ x, DifferentiableOn ℂ (fun z => F z x) U)
    (hp : Continuous φ) (hs : HasCompactSupport φ) :
    DifferentiableOn ℂ (fun z => ∫ x, F z x * φ x ∂μ) U := by
  refine holomorphic_integral μ (F := fun w x => F w x * φ x) ho ?_
    (fun x => (hd x).mul_const _) ?_
  · intro w hw
    have h : Continuous (F w) :=
      hc.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨hw,mem_univ x⟩
    exact h.mul hp
  intro K hK hk
  have hx : IsCompact (tsupport φ) := hs
  obtain ⟨C,hC⟩ := (hK.prod hx).exists_bound_of_continuousOn (hc.mono (prod_mono hk (subset_univ _)))
  have hi : Integrable φ μ := hp.integrable_of_hasCompactSupport hs
  refine ⟨_,hi.norm.const_mul C,fun w hw x => ?_⟩
  rw [norm_mul]
  by_cases h : φ x = 0
  · simp [h]
  exact mul_le_mul_of_nonneg_right (hC (w,x) ⟨hw,subset_tsupport _ h⟩) (norm_nonneg _)

end TensorWightman.QFT.Forward
