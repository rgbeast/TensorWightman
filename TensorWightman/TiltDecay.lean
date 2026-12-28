module

public import TensorWightman.SpectralTilt

@[expose] public section

/-!
# Rapid decay on the growing side of a spectral half-space

An inverse imaginary translation makes the compact spectral test
decay exponentially. Uniform control of every Schwartz seminorm
allows any fixed polynomial loss in the height.
-/

noncomputable section
open Set Function Filter Topology
open scoped Real

namespace TensorWightman.QFT.Tilt
open Residual

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
    {L : Form P} {f : SchwartzMap P ℂ}

def down (t : ℝ) : ℂ := -(t * Complex.I)

lemma down_im (t : ℝ) : (down t).im = -t := by simp [down]

omit [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] in
lemma cost {t : ℝ} (ht : 1 ≤ t) (L : Form P) {p : P}
    (hp : 1 ≤ (Complex.I * L p).re) {i j : ℕ} (hi : i ≤ j) :
    ‖iteratedFDeriv ℝ i (fun x => Complex.exp ((down t • L) x)) p‖ ≤
      Real.exp (-t) * (t^j * ‖L‖^i) := by
  have ht0 := zero_le_one.trans ht
  apply (exp_jet _ _ _).trans
  apply mul_le_mul _ _ (by positivity) (Real.exp_pos _).le
  · rw [Complex.norm_exp,Real.exp_le_exp]
    change (-(t * Complex.I) * L p).re ≤ _
    rw [neg_mul,mul_assoc,Complex.neg_re,Complex.re_ofReal_mul,neg_le_neg_iff]
    exact le_mul_of_one_le_right ht0 hp
  rw [_root_.norm_smul (down t) L,mul_pow]
  have hn : ‖down t‖ = t := by
    rw [down,norm_neg,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg ht0]
  rw [hn]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht hi) (by positivity)

theorem Strict.seminorm (h : Strict L f) (k j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t →
      SchwartzMap.seminorm ℂ k j (tilt L f (down t)) ≤ C * (t^j * Real.exp (-t)) := by
  let C := ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * ‖L‖^i * SchwartzMap.seminorm ℂ k (j-i) f
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (apply_nonneg _ _)
  refine ⟨C,hC,fun t ht => ?_⟩
  have ht0 := zero_lt_one.trans_le ht
  have he : ⇑(tilt L f (down t)) = fun x => Complex.exp ((down t • L) x) * f x := by
    funext x
    rw [h.apply (by rw [down_im];exact neg_neg_of_pos ht0),mul_comm]
    rfl
  apply SchwartzMap.seminorm_le_bound ℂ k j _ (by positivity)
  intro p
  rw [he]
  by_cases hp : p ∈ tsupport ⇑f
  · apply (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le
      (down t • L).contDiff.cexp f.smooth' p (n := j) (by simp)) (by positivity)).trans
    dsimp only [C]
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hu := cost ht L (h.lower p hp) (j := j) (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) (j.choose i)))
      (norm_nonneg (iteratedFDeriv ℝ (j-i) f p))) (pow_nonneg (norm_nonneg p) k)).trans
    have hs := mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℂ k (j-i) f p)
      (show 0 ≤ (j.choose i : ℝ) * ‖L‖^i * (t^j * Real.exp (-t)) by positivity)
    linarith only [hs]
  have hz : iteratedFDeriv ℝ j (fun x => Complex.exp ((down t • L) x) * f x) p = 0 := by
    by_contra hn
    apply (notMem_tsupport_iff_eventuallyEq.mpr
      (show (fun x => Complex.exp ((down t • L) x) * f x) =ᶠ[𝓝 p] (fun _ => 0) from ?_))
      (support_iteratedFDeriv_subset j hn)
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hp] with x hx
    change f x = 0 at hx
    rw [hx,mul_zero]
  rw [hz,norm_zero,mul_zero]
  positivity

theorem Strict.decay (h : Strict L f) (N : ℕ) :
    Tendsto (fun t : ℝ => ((t^N : ℝ) : ℂ) • tilt L f (down t)) atTop (𝓝 0) := by
  apply ((schwartz_withSeminorms ℂ P ℂ).tendsto_nhds _ _).mpr
  rintro ⟨k,j⟩ ε hε
  obtain ⟨C,_,hb⟩ := h.seminorm k j
  have ht : Tendsto (fun t : ℝ => C * (t^(N+j) * Real.exp (-t))) atTop (𝓝 0) := by
    simpa using! (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (N+j)).const_mul C
  filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually (gt_mem_nhds hε)] with t hr hm
  rw [sub_zero]
  apply lt_of_le_of_lt _ hm
  change SchwartzMap.seminorm ℂ k j (_ • _) ≤ _
  rw [map_smul_eq_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hr) N)]
  apply (mul_le_mul_of_nonneg_left (hb t hr) (pow_nonneg (zero_le_one.trans hr) N)).trans
  rw [pow_add]
  exact le_of_eq (by ring)

end TensorWightman.QFT.Tilt
