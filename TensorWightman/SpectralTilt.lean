module

public import TensorWightman.ForwardRates

@[expose] public section

open scoped ContDiff

/-!
# Holomorphic multipliers on compact spectral tests

Here the support is strictly on the growing side of the proposed
spectral half-space. The multiplier is evaluated at negative imaginary
parameters, where it damps that support.
-/

noncomputable section
open Set Function Filter Topology
open scoped Real

namespace TensorWightman.QFT.Tilt
open Residual

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
    {L : Form P} {f : SchwartzMap P ℂ}

def multiplyR (f : SchwartzMap P ℂ) : SchwartzMap P ℂ →L[ℝ] SchwartzMap P ℂ :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ) (Modulation.growth f)

def multiply (f : SchwartzMap P ℂ) : SchwartzMap P ℂ →L[ℂ] SchwartzMap P ℂ where
  toFun := multiplyR f
  map_add' := (multiplyR f).map_add
  map_smul' := by
    intro c g
    apply SchwartzMap.ext
    intro p
    exact mul_assoc c (g p) (f p)
  cont := (multiplyR f).continuous

structure Strict (L : Form P) (f : SchwartzMap P ℂ) : Prop where
  compact : HasCompactSupport ⇑f
  pure : ∀ p, (L p).re = 0
  lower : ∀ p ∈ tsupport ⇑f, 1 ≤ (Complex.I * L p).re

def tilt (L : Form P) (f : SchwartzMap P ℂ) (z : ℂ) : SchwartzMap P ℂ :=
  multiply f (packet (tsupport ⇑f) (z • L))

omit [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] in
lemma Strict.inside (h : Strict L f) {z : ℂ} (hz : z.im < 0) :
    z • L ∈ Residual.interior (tsupport ⇑f) := by
  obtain ⟨C,hC⟩ := (show IsCompact (tsupport ⇑f) from h.compact).exists_bound_of_continuousOn
    continuousOn_id
  let B := |C|+1
  have hb : 0 < B := by dsimp only [B]; positivity
  refine ⟨-z.im/B,div_pos (neg_pos.mpr hz) hb,fun x hx => ?_⟩
  have hh : ‖x‖ ≤ B := (hC x hx).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  have hm := h.lower x hx
  change (z * L x).re ≤ _
  rw [Complex.mul_re,h.pure,mul_zero,zero_sub]
  simp only [Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub] at hm
  rw [neg_le_neg_iff]
  apply le_trans _ (show -z.im ≤ z.im * (L x).im from by nlinarith)
  exact (mul_le_mul_of_nonneg_left hh (div_pos (neg_pos.mpr hz) hb).le).trans_eq
    (div_mul_cancel₀ _ hb.ne')

lemma Strict.apply (h : Strict L f) {z : ℂ} (hz : z.im < 0) (p : P) :
    tilt L f z p = f p * Complex.exp (z * L p) := by
  change packet (tsupport ⇑f) (z • L) p * f p = _
  by_cases hp : f p = 0
  · simp [hp]
  rw [(packet_near (h.inside hz) (subset_tsupport _ hp)).eq_of_nhds,mul_comm]
  rfl

theorem Strict.analytic (h : Strict L f) (W : SchwartzMap P ℂ →L[ℂ] ℂ) {z : ℂ}
    (hz : z.im < 0) : AnalyticAt ℂ (fun w => W (tilt L f w)) z := by
  let A := (ContinuousLinearMap.id ℂ ℂ).smulRight L
  have ha : A z ∈ Residual.interior (tsupport ⇑f) := h.inside hz
  exact (Joint.analytic (W.comp (multiply f)) _ ha).comp (A.analyticAt z)

/-- A test can absorb one fixed unit of inverse damping on its compact support. -/
theorem Strict.undo (h : Strict L f) :
    ∃ g : SchwartzMap P ℂ, Strict L g ∧ tilt L g (-Complex.I) = f := by
  let u := fun p => Complex.exp (Complex.I * L p)
  have hs : ContDiff ℝ ∞ u := (contDiff_const.mul L.contDiff).cexp
  have hc := h.compact.mul_right (f' := u)
  let g := testOfCompact (fun p => f p * u p) ((f.smooth ⊤).mul hs) hc
  have hsub : tsupport ⇑g ⊆ tsupport ⇑f := by
    apply closure_mono
    intro x hx h0
    apply hx
    change f x * u x = 0
    rw [h0,zero_mul]
  have hg : Strict L g := ⟨hc,h.pure,fun _ hx => h.lower _ (hsub hx)⟩
  refine ⟨g,hg,SchwartzMap.ext fun x => ?_⟩
  rw [hg.apply (by simp)]
  change f x * Complex.exp (Complex.I * L x) * _ = _
  rw [mul_assoc,← Complex.exp_add,neg_mul,add_neg_cancel,Complex.exp_zero,mul_one]

end TensorWightman.QFT.Tilt
