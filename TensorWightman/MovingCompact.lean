module

public import TensorWightman.MovingTests
public import TensorWightman.Carriers
public import TensorWightman.Tests

@[expose] public section

open scoped ContDiff

/-!
# A moving compact test at a weak boundary

The kernels need only be continuous eventually and may grow arbitrarily
at infinity. Localization to a fixed compact neighborhood permits a
Schwartz-space uniform boundedness argument along every sequence.
-/

noncomputable section
open Set Function Filter Topology Metric MeasureTheory
open scoped Real

namespace TensorWightman.QFT.Schwartz

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

lemma paired_integrable {g : X → ℂ} (hc : Continuous g)
    (hs : HasCompactSupport g) (f : S X) :
    Integrable (fun x => g x * f x) μ :=
  (hc.mul f.continuous).integrable_of_hasCompactSupport hs.mul_right

def compactForm {g : X → ℂ} (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (hc : Continuous g) (hs : HasCompactSupport g) : S X →L[ℂ] ℂ :=
  SchwartzMap.mkCLMtoNormedSpace (fun f => ∫ x, g x * f x ∂μ)
    (fun f a => by
      simp only [add_apply,mul_add]
      exact integral_add (paired_integrable hc hs f) (paired_integrable hc hs a))
    (fun c f => by
      change (∫ x, g x * (c * f x) ∂μ) = c * ∫ x, g x * f x ∂μ
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x => mul_left_comm _ _ _))
    (by
      refine ⟨{(0,0)},∫ x, ‖g x‖ ∂μ,integral_nonneg fun _ => norm_nonneg _,fun f => ?_⟩
      rw [Finset.sup_singleton,← integral_mul_const]
      refine norm_integral_le_of_norm_le
        ((hc.integrable_of_hasCompactSupport hs).norm.mul_const _) ?_
      filter_upwards with x
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℂ _ _) (norm_nonneg _))

variable [FiniteDimensional ℝ X]

omit [MeasurableSpace X] [BorelSpace X] in
lemma smooth_cover {K : Set X} (hk : IsCompact K) :
    ∃ g : X → ℂ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ ∀ x ∈ K, g x = 1 := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn continuousOn_id
  let p : ContDiffBump (0 : X) := ⟨|C|+1,|C|+2,by positivity,by linarith⟩
  refine ⟨Complex.ofReal ∘ p,Complex.ofRealCLM.contDiff.comp p.contDiff,
    p.hasCompactSupport.comp_left Complex.ofReal_zero,fun x hx => ?_⟩
  have hp : x ∈ closedBall (0:X) p.rIn := by
    rw [mem_closedBall,dist_zero_right]
    exact (hC _ hx).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  rw [comp_apply,p.one_of_mem_closedBall hp]
  exact Complex.ofReal_one

theorem compact_moving_zero {I : Type} {L : Filter I} [L.IsCountablyGenerated]
    {A : I → X → ℂ} (ha : ∀ᶠ i in L, Continuous (A i))
    (hw : ∀ f : S X, HasCompactSupport ⇑f →
      Tendsto (fun i => ∫ x, A i x * f x ∂μ) L (𝓝 0))
    {v : I → S X} {f : S X} (hv : Tendsto v L (𝓝 f))
    {K : Set X} (hk : IsCompact K) (he : ∀ᶠ i in L, support ⇑(v i) ⊆ K) :
    Tendsto (fun i => ∫ x, A i x * v i x ∂μ) L (𝓝 0) := by
  classical
  obtain ⟨g,hg,hs,hg1⟩ := smooth_cover hk
  let B (i : I) : S X →L[ℂ] ℂ :=
    if h : Continuous (A i) then compactForm μ (h.mul hg.continuous) hs.mul_left else 0
  have hb (a : S X) : Tendsto (fun i => B i a) L (𝓝 0) := by
    let b := testOfCompact (fun x => g x * a x) (hg.mul (a.smooth ⊤)) (hs.mul_right (f' := ⇑a))
    have hc : HasCompactSupport ⇑b := hs.mul_right (f' := ⇑a)
    apply (hw b hc).congr'
    filter_upwards [ha] with i hi
    rw [show B i = compactForm μ (hi.mul hg.continuous) hs.mul_left by simp [B,hi]]
    change (∫ x, A i x * (g x * a x) ∂μ) = ∫ x, (A i x * g x) * a x ∂μ
    exact integral_congr_ae (ae_of_all _ fun _ => (mul_assoc _ _ _).symm)
  have ht : Tendsto (fun i => B i (v i)) L (𝓝 0) := by
    refine tendsto_iff_seq_tendsto.mpr fun u hu => ?_
    exact moving_sequence (A := B ∘ u) (D := 0) (fun a => (hb a).comp hu) (hv.comp hu)
  apply ht.congr'
  filter_upwards [ha,he] with i hi h
  rw [show B i = compactForm μ (hi.mul hg.continuous) hs.mul_left by simp [B,hi]]
  change (∫ x, A i x * g x * v i x ∂μ) = _
  apply integral_congr_ae
  filter_upwards with x
  by_cases h0 : v i x = 0
  · simp [h0]
  rw [hg1 _ (h h0),mul_one]

end TensorWightman.QFT.Schwartz
