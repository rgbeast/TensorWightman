module

public import TensorWightman.Carriers
public import TensorWightman.Fourier

@[expose] public section

/-!
# Compact Schwartz tests separate continuous densities

The argument also covers a zero-dimensional source. Only the full
support and local finiteness of the measure enter.
-/

noncomputable section
open Set Function Filter Topology Metric MeasureTheory
open scoped Real

namespace TensorWightman.QFT

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]

theorem zero_of_compact_pairings {g : X → ℂ} (hg : Continuous g)
    (h : ∀ f : SchwartzMap X ℂ, HasCompactSupport ⇑f → (∫ x, g x * f x ∂μ) = 0)
    (x : X) : g x = 0 := by
  by_contra hn
  have hr := norm_pos_iff.mpr hn
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := x)) _ (half_pos hr)
  let p : ContDiffBump x := ⟨δ/2,δ,half_pos hδ,half_lt_self hδ⟩
  have hf : HasCompactSupport (Complex.ofReal ∘ p.normed μ) :=
    p.hasCompactSupport_normed.comp_left Complex.ofReal_zero
  let f := testOfCompact (Complex.ofReal ∘ p.normed μ)
    (Complex.ofRealCLM.contDiff.comp p.contDiff_normed)
    hf
  have hs : HasCompactSupport ⇑f := hf
  have hi : Integrable (fun y => g y * f y) μ := (hg.mul f.continuous).integrable_of_hasCompactSupport (μ := μ)
    (hs.mul_left (f := g))
  have hp : Integrable (p.normed μ) μ :=
    p.continuous_normed.integrable_of_hasCompactSupport p.hasCompactSupport_normed
  have ht : ‖(∫ y, g y * f y ∂μ) - ∫ y, p.normed μ y • g x ∂μ‖ ≤
      ∫ y, p.normed μ y * (‖g x‖/2) ∂μ := by
    rw [← integral_sub hi (hp.smul_const _)]
    apply norm_integral_le_of_norm_le (hp.mul_const _)
    filter_upwards with y
    change ‖g y * (p.normed μ y : ℂ) - p.normed μ y • g x‖ ≤ _
    rw [mul_comm,← smul_eq_mul,Complex.coe_smul,← smul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (p.nonneg_normed _)]
    by_cases hy : p.normed μ y = 0
    · simp [hy]
    have hm : y ∈ ball x δ := p.support_normed_eq.subset hy
    exact mul_le_mul_of_nonneg_left (show ‖g y - g x‖ ≤ ‖g x‖/2 by rw [← dist_eq_norm]; exact (hc (mem_ball.mp hm)).le) (p.nonneg_normed _)
  rw [h f hs,integral_smul_const,integral_mul_const,p.integral_normed,one_smul,
    one_mul,zero_sub,norm_neg] at ht
  exact not_le_of_gt (half_lt_self hr) ht

end TensorWightman.QFT
