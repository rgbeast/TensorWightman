module

public import TensorWightman.LocalSpectrum

@[expose] public section

/-!
# Uniqueness on the upper half-plane with zero continuous boundary

The maximum principle is applied inside one bounded domain at a time.
There is no boundedness requirement at infinity.
-/

noncomputable section
open Set Function Filter Topology Metric
open scoped Real

namespace TensorWightman.QFT.Reeh

variable {f : ℂ → ℂ}

theorem Hol.zero_boundary (h : Hol f) (he : ∀ t : ℝ, f t = 0)
    {z : ℂ} (hz : z ∈ upper) : f z = 0 := by
  let R := ‖weight z‖ + 1
  have hr : ‖weight z‖ < R := lt_add_one _
  have hp : 0 < R := (norm_nonneg _).trans_lt hr
  let U := {w : ℂ | ‖weight w‖ < R} ∩ upper
  have ho : IsOpen U := (isOpen_lt (by unfold weight kernel; fun_prop)
    continuous_const).inter open_upper
  have hm : z ∈ U := ⟨hr,hz⟩
  have hb : Bornology.IsBounded U := by
    apply (isBounded_ball (x := (0 : ℂ)) (r := R)).subset
    intro w hw
    rw [mem_ball,dist_zero_right]
    exact lt_of_le_of_lt (weight_size (subset hw.2)).2 hw.1
  have hh : closure U ⊆ closed := closure_minimal (inter_subset_right.trans subset) closed_upper
  obtain ⟨M,hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn (h.cont.mono hh)
  have hm0 := (norm_nonneg _).trans (hM _ (subset_closure hm))
  have est (n : ℕ) : ‖Reeh.reduce n f z‖ ≤ M / R ^ (n+1) := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le hb
      ⟨(h.reduce n).diff.mono inter_subset_right,(h.reduce n).cont.mono hh⟩ ?_ (subset_closure hm)
    intro w hw
    rw [ho.frontier_eq] at hw
    rw [Reeh.reduce,norm_div,norm_pow]
    by_cases hi : w ∈ upper
    · have hwR : R ≤ ‖weight w‖ := le_of_not_gt fun hlt => hw.2 ⟨hlt,hi⟩
      exact (div_le_div_of_nonneg_right (hM w hw.1) (by positivity)).trans
        (div_le_div_of_nonneg_left hm0 (by positivity) (pow_le_pow_left₀ hp.le hwR _))
    have hw0 : w.im = 0 := le_antisymm (not_lt.mp hi) (hh hw.1)
    have e : f w = 0 := by simpa only [show (w.re : ℂ) = w from Complex.ext rfl hw0.symm] using! he w.re
    rw [e,norm_zero,zero_div]
    positivity
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (norm_nonneg _) hp.le)
    ((div_lt_one hp).mpr hr)
  have hl : Tendsto (fun n : ℕ => M * (‖weight z‖ / R) ^ (n+1)) atTop (𝓝 0) := by
    simpa using! (ht.comp (tendsto_add_atTop_nat 1)).const_mul M
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto hl
  filter_upwards with n
  have ht := est n
  rw [Reeh.reduce,norm_div,norm_pow,div_le_iff₀ (pow_pos (norm_pos_iff.mpr
    (weight_ne (subset hz))) _)] at ht
  rw [div_pow,← mul_div_assoc,mul_comm M, mul_div_assoc, mul_comm]
  exact ht

theorem zero_of_upper_limit (hf : DifferentiableOn ℂ f upper)
    (he : ∀ t : ℝ, Tendsto f (𝓝[upper] (t : ℂ)) (𝓝 0))
    {z : ℂ} (hz : z ∈ upper) : f z = 0 := by
  classical
  let g := upper.piecewise f (fun _ => (0:ℂ))
  have e : EqOn g f upper := fun _ h => piecewise_eq_of_mem _ _ _ h
  have h : Hol g := by
    refine ⟨hf.congr e,?_⟩
    intro w hw
    by_cases hi : w ∈ upper
    · exact (((hf.congr e).continuousOn.continuousAt
        (open_upper.mem_nhds hi))).continuousWithinAt
    have hw0 : w.im = 0 := le_antisymm (not_lt.mp hi) hw
    have t := he w.re
    rw [show (w.re : ℂ) = w from Complex.ext rfl hw0.symm] at t
    have h0 : g w = 0 := piecewise_eq_of_notMem _ _ _ hi
    unfold ContinuousWithinAt
    rw [h0]
    exact (t.piecewise (tendsto_const_nhds (x := (0:ℂ)))).mono_left nhdsWithin_le_nhds
  rw [← e hz]
  exact h.zero_boundary (fun t => piecewise_eq_of_notMem _ _ _ (by simp [upper])) hz

end TensorWightman.QFT.Reeh
