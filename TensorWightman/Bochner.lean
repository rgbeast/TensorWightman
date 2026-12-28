module

public import TensorWightman.Positive

@[expose] public section

open scoped ContDiff

/-! Representation of positive-type functions by finite measures. -/
section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}
namespace Bochner
open scoped FourierTransform

namespace D
open Real (smoothTransition)

def level (a : D) (i : ℕ) : D :=
  ⟨fun x => smoothTransition (a x - i),
    Real.smoothTransition.contDiff.comp ((smooth a).sub contDiff_const),
    (compact a).comp_left (g := fun t => smoothTransition (t-i))
      (Real.smoothTransition.zero_of_nonpos (by simp))⟩

lemma level_nonneg (a : D) (i : ℕ) (p : H4) : 0 ≤ level a i p :=
  Real.smoothTransition.nonneg _

lemma level_le (a : D) (i : ℕ) (p : H4) : level a i p ≤ 1 :=
  Real.smoothTransition.le_one _

lemma level_zero (a : D) (i : ℕ) {p : H4} (hp : a p ≤ i) : level a i p = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hp)

lemma level_one (a : D) (i : ℕ) {p : H4} (hp : (i:ℝ) + 1 ≤ a p) : level a i p = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ a p - i)

lemma level_overlap (a : D) (i : ℕ) (p : H4)
    (hp : p ∈ tsupport (level a (i+1) : H4 → ℝ)) : level a i p = 1 := by
  suffices ht : tsupport (level a (i+1) : H4 → ℝ) ⊆ {x | (i:ℝ) + 1 ≤ a x} from
    level_one a i (ht hp)
  apply closure_minimal _ (isClosed_le continuous_const (cont a))
  intro x hx
  exact le_of_not_gt fun hlt => hx (level_zero a (i+1) (by simpa using! hlt.le))

def layers (a : D) (n : ℕ) : D := ∑ i ∈ Finset.range n, level a i

lemma layers_at (a : D) (n : ℕ) (p : H4) :
    layers a n p = ∑ i ∈ Finset.range n, level a i p := by
  induction n with
  | zero => simp [layers]
  | succ n ih =>
    unfold layers at ih ⊢
    rw [Finset.sum_range_succ,add_at,ih,Finset.sum_range_succ]

lemma layers_point (a : D) (n : ℕ) (p : H4) (hp : 0 ≤ a p) (hn : a p ≤ n) :
    a p ≤ layers a n p + 1 ∧ layers a n p ≤ a p + 1 := by
  induction n with
  | zero =>
    simp only [layers_at,Finset.range_zero,Finset.sum_empty,Nat.cast_zero] at *
    constructor <;> linarith
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    have ht : layers a (n+1) = layers a n + level a n := Finset.sum_range_succ _ _
    rw [ht,add_at]
    by_cases he : a p ≤ n
    · rw [level_zero a n he,add_zero]
      exact ih he
    have hs : layers a n p = n := by
      rw [layers_at]
      have h₁ : ∀ j ∈ Finset.range n, level a j p = 1 := by
        intro j hj
        apply level_one
        have hk : (j:ℝ) + 1 ≤ n := by exact_mod_cast (Finset.mem_range.mp hj : j+1 ≤ n)
        linarith
      rw [Finset.sum_congr rfl h₁]
      simp
    rw [hs]
    constructor <;> linarith [level_nonneg a n p,level_le a n p]

lemma bound (a : D) : ∃ n : ℕ, ∀ p, |a p| ≤ n := by
  obtain ⟨R,hr⟩ := (compact a).exists_bound_of_continuousOn (cont a).continuousOn
  obtain ⟨n,hn⟩ := exists_nat_gt R
  refine ⟨n,fun p => ?_⟩
  by_cases hp : a p = 0
  · simp [hp]
  · exact (hr p (subset_closure (show p ∈ support (a : H4 → ℝ) from hp))).trans hn.le

lemma layers_control {a b : D} {n : ℕ} (ha : ∀ p, 0 ≤ a p) (hn : ∀ p, |a p| ≤ n)
    (hb : ∀ p, 0 ≤ b p) (hp : ∀ p, a p ≠ 0 → b p = 1) (p : H4) :
    a p ≤ layers a n p + b p ∧ layers a n p ≤ a p + b p ∧ level a 0 p ≤ b p := by
  by_cases hz : a p = 0
  · have h₀ (i : ℕ) : level a i p = 0 := level_zero a i (by rw [hz]; positivity)
    simpa only [layers_at,h₀,Finset.sum_const_zero,hz,zero_add,and_self] using! hb p
  · rw [hp p hz]
    have he := layers_point a n p (ha p) ((le_abs_self _).trans (hn p))
    exact ⟨he.1,he.2,level_le _ _ _⟩

end D

end Bochner
end TensorWightman.QFT.Last
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}
namespace Bochner
open scoped FourierTransform

open D (layers level)
variable {L J : D →ₗ[ℝ] ℝ}

def Compares (L J : D →ₗ[ℝ] ℝ) :=
  ∀ a b : D, (∀ p, a p ≤ 1) → (∀ p, 0 ≤ b p) →
    (∀ p ∈ tsupport (a : H4 → ℝ), b p = 1) → L a ≤ J b

lemma estimate (h : Positive L) (g : Positive J) (k : Compares L J) (a b : D)
    (ha : ∀ p, 0 ≤ a p) (hb : ∀ p, 0 ≤ b p) (hp : ∀ p, a p ≠ 0 → b p = 1) :
    L a ≤ J a + (2 * L b + J b) := by
  obtain ⟨n,hn⟩ := D.bound a
  have hc := D.layers_control ha hn hb hp
  have h₁ : L a ≤ L (layers a n) + L b :=
    (h.mono (a := a) (b := layers a n+b) fun p => (hc p).1).trans_eq (map_add _ _ _)
  have h₂ : J (layers a n) ≤ J a + J b :=
    (g.mono (a := layers a n) (b := a+b) fun p => (hc p).2.1).trans_eq (map_add _ _ _)
  have h₃ : L (layers a n) ≤ L (layers a (n+1)) := by
    unfold D.layers
    rw [Finset.sum_range_succ,map_add]
    exact le_add_of_nonneg_right (h _ (D.level_nonneg _ _))
  have h₄ : L (layers a (n+1)) ≤ J (layers a n) + L b := by
    unfold D.layers
    rw [Finset.sum_range_succ',map_add,map_sum,map_sum]
    apply add_le_add _ (h.mono fun p => (hc p).2.2)
    apply Finset.sum_le_sum
    exact fun i _ => k _ _ (D.level_le _ _) (D.level_nonneg _ _) (D.level_overlap a i)
  linarith

lemma compare_values (h : Positive L) (g : Positive J) (k : Compares L J)
    (a : D) (ha : ∀ p, 0 ≤ a p) : L a ≤ J a := by
  obtain ⟨b,hb,hp⟩ := D.plateau (D.compact a)
  have hb₀ : ∀ p, 0 ≤ b p := fun p => (hb p).1
  by_contra! he
  let c := (2 * L b + J b + 1) / (L a - J a)
  have hc : 0 < c :=
    div_pos (by have := h b hb₀; have := g b hb₀; positivity) (sub_pos.mpr he)
  have ht : ∀ p, (c • a) p ≠ 0 → b p = 1 := by
    intro p hn
    apply hp p
    apply subset_closure
    intro hz
    exact hn (mul_eq_zero_of_right c (show a p = 0 from hz))
  have hh := estimate h g k (c • a) b (fun p => mul_nonneg hc.le (ha p)) hb₀ ht
  rw [_root_.map_smul,_root_.map_smul,smul_eq_mul,smul_eq_mul] at hh
  have eq : c * (L a - J a) = 2 * L b + J b + 1 := div_mul_cancel₀ _ (sub_ne_zero.mpr he.ne')
  linarith

lemma Positive.represents_nonneg (h : Positive L) (a : D) (ha : ∀ p, 0 ≤ a p) :
    L a = evaluation h.measure a := by
  have hi := evaluation_positive h.measure
  exact le_antisymm
    (compare_values h hi (fun _ _ x y z => (h.comparison x y z).1) a ha)
    (compare_values hi h (fun _ _ x y z => (h.comparison x y z).2) a ha)

theorem Positive.represents (h : Positive L) (a : D) :
    L a = ∫ p, a p ∂h.measure := by
  obtain ⟨n,hn⟩ := D.bound a
  obtain ⟨b,hb,hp⟩ := D.plateau (D.compact a)
  let c := (n:ℝ) • b
  have hc (p) : 0 ≤ c p := mul_nonneg (Nat.cast_nonneg _) (hb p).1
  have hv (p) : 0 ≤ (a+c) p := by
    by_cases hz : a p = 0
    · rw [D.add_at,hz,zero_add]
      exact hc p
    change 0 ≤ a p + (n:ℝ) * b p
    rw [hp p (subset_closure (show p ∈ support (a : H4 → ℝ) from hz)),mul_one]
    linarith [(abs_le.mp (hn p)).1]
  have he := h.represents_nonneg _ hv
  rw [map_add,map_add,h.represents_nonneg c hc] at he
  exact add_right_cancel he

end Bochner
end TensorWightman.QFT.Last
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}
namespace Bochner
open scoped FourierTransform

def realPart (f : Test) (h : HasCompactSupport ⇑f) : D :=
  ⟨fun x => (f x).re,Complex.reCLM.contDiff.comp f.smooth',
    h.comp_left Complex.zero_re⟩

def imagPart (f : Test) (h : HasCompactSupport ⇑f) : D :=
  ⟨fun x => (f x).im,Complex.imCLM.contDiff.comp f.smooth',
    h.comp_left Complex.zero_im⟩

lemma parts (f : Test) (h : HasCompactSupport ⇑f) :
    f = D.complex (realPart f h) + Complex.I • D.complex (imagPart f h) := by
  apply SchwartzMap.ext
  intro x
  change f x = ((f x).re : ℂ) + Complex.I * ((f x).im : ℂ)
  rw [mul_comm,Complex.re_add_im]

namespace Regular
variable (h : Regular M u)

def lawMeasure (h : Regular M u) := h.positive.measure

instance finite_compacts (h : Regular M u) : IsFiniteMeasureOnCompacts h.lawMeasure :=
  h.positive.finiteOnCompacts

lemma compact_real (a : D) :
    read M u (D.complex a) = ∫ p, D.complex a p ∂h.lawMeasure := by
  rw [h.real_value,h.positive.represents]
  exact (integral_ofReal (𝕜 := ℂ) (f := (a : H4 → ℝ)) (μ := h.lawMeasure)).symm

lemma compact_eval (a : Test) (ha : HasCompactSupport ⇑a) :
    read M u a = ∫ p, a p ∂h.lawMeasure := by
  have hi (b : D) : Integrable (D.complex b) h.lawMeasure :=
    (b.int h.lawMeasure).ofReal
  have he : ∀ b c : D,
      read M u (D.complex b + Complex.I • D.complex c) =
      ∫ p, (D.complex b + Complex.I • D.complex c) p ∂h.lawMeasure := by
    intro b c
    rw [h.add,read_smul,h.compact_real,h.compact_real]
    simp only [add_apply,smul_apply,smul_eq_mul]
    rw [integral_add (hi b) ((hi c).const_mul _),integral_const_mul]
  exact (congrArg (read M u) (parts a ha)).trans
    ((he _ _).trans (congrArg (fun f : Test => ∫ p, f p ∂h.lawMeasure) (parts a ha).symm))

end Regular

end Bochner
end TensorWightman.QFT.Last
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}
namespace Bochner
open scoped FourierTransform

lemma smooth_mode (x : H4) : ContDiff ℝ ∞ (mode x) :=
  (Residual.waves (ContinuousLinearEquiv.refl ℝ H4) x).contDiff.cexp

def dilate (a : D) {R : ℝ} (hR : 0 < R) : D :=
  ⟨fun p => a (R⁻¹ • p),(a.smooth).comp (show ContDiff ℝ ∞ (fun p : H4 => R⁻¹ • p) by fun_prop),
    (a.compact).comp_smul (inv_ne_zero hR.ne')⟩

lemma complex_support (a : D) : HasCompactSupport ⇑(D.complex a) :=
  a.compact.comp_left Complex.ofReal_zero

def window (a : D) (x : H4) : Test :=
  testOfCompact (fun p => mode x p * D.complex a p)
    ((smooth_mode x).mul (D.complex a).smooth') (complex_support a).mul_left

lemma window_support (a : D) (x : H4) : HasCompactSupport ⇑(window a x) :=
  HasCompactSupport.mul_left (f := mode x) (complex_support a)

lemma window_at (a : D) (x p : H4) : window a x p = mode x p * ↑(a p) := rfl

lemma window_origin (a : D) : window a 0 = D.complex a := by
  apply SchwartzMap.ext
  intro p
  rw [window_at,D.complex_at]
  simp [mode]

lemma mode_cancel (x z p : H4) (R : ℝ) :
    mode (-(x+R⁻¹ • z)) p * mode x p = mode (-z) (R⁻¹ • p) := by
  rw [← mode_add,show -(x+R⁻¹ • z)+x = R⁻¹ • -z by rw [smul_neg]; abel]
  simp only [mode,real_inner_smul_left,real_inner_smul_right]

theorem window_transform (a : D) (x z : H4) {R : ℝ} (hR : 0 < R) :
    transform (window (dilate a hR) x) (x + R⁻¹ • z) =
      R ^ Module.finrank ℝ H4 • transform (D.complex a) z := by
  rw [forward,forward,← Measure.integral_comp_inv_smul_of_nonneg _ _ hR.le]
  apply integral_congr_ae
  filter_upwards with p
  rw [window_at,← mul_assoc,mode_cancel]
  rfl

def localAverage (M : Motion E) (u : E) (a : D) (x : H4) (R : ℝ) :=
  ∫ z, transform (D.complex a) z * coefficient M u (x + R⁻¹ • z)

omit [CompleteSpace E] in
theorem read_window (M : Motion E) (u : E) (a : D) (x : H4) {R : ℝ} (hR : 0 < R) :
    read M u (window (dilate a hR) x) = localAverage M u a x R := by
  rw [← smul_right_inj (pow_ne_zero (Module.finrank ℝ H4) hR.ne')]
  rw [read,← integral_add_left_eq_self _ x]
  unfold localAverage
  rw [← Measure.integral_comp_inv_smul_of_nonneg _ _ hR.le,← integral_smul]
  apply integral_congr_ae
  filter_upwards with z
  rw [window_transform a x z hR,smul_mul_assoc]

end Bochner
end TensorWightman.QFT.Last
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}
namespace Bochner
open scoped FourierTransform

def bump : ContDiffBump (0:H4) := ⟨1,2,zero_lt_one,by norm_num⟩
def plate : D := ⟨bump,bump.contDiff,bump.hasCompactSupport⟩

lemma plate_one {p : H4} (hp : ‖p‖ ≤ 1) : plate p = 1 :=
  bump.one_of_mem_closedBall (by rwa [Metric.mem_closedBall,dist_zero_right])

lemma plate_nonneg (p : H4) : 0 ≤ plate p := bump.nonneg
lemma plate_le (p : H4) : plate p ≤ 1 := bump.le_one

lemma expanding {K : Set H4} (hk : IsCompact K) :
    ∀ᶠ R : ℝ in atTop, ∀ p ∈ K, plate (R⁻¹ • p) = 1 := by
  obtain ⟨r,hr,h⟩ := hk.isBounded.subset_closedBall_lt 0 (0:H4)
  filter_upwards [eventually_ge_atTop r] with R hR
  have ht := hr.trans_le hR
  intro p hp
  apply plate_one
  have hm := h hp
  rw [Metric.mem_closedBall,dist_zero_right] at hm
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le),inv_mul_le_iff₀ ht,mul_one]
  exact hm.trans hR

lemma unit_integral : (∫ z, transform (D.complex plate) z) = 1 := by
  have he := inverse (D.complex plate) 0
  simpa [mode,plate_one (p := 0) (by simp)] using! he.symm

omit [CompleteSpace E] in
lemma Regular.average_limit (h : Regular M u) (x : H4) :
    Tendsto (localAverage M u plate x) atTop (𝓝 (coefficient M u x)) := by
  let f := transform (D.complex plate)
  let G := fun R z => f z * coefficient M u (x + (R:ℝ)⁻¹ • z)
  have hm : ∀ᶠ R in atTop, AEStronglyMeasurable (G R) volume := by
    filter_upwards with R
    exact (f.continuous.mul (h.coefficient_cont.comp
      (show Continuous (fun z : H4 => x + R⁻¹ • z) by fun_prop))).aestronglyMeasurable
  have hi := (f.integrable (μ := volume)).norm.mul_const (‖u‖ * ‖u‖)
  have hb : ∀ᶠ R in atTop, ∀ᵐ z ∂volume, ‖G R z‖ ≤ ‖f z‖ * (‖u‖ * ‖u‖) := by
    filter_upwards with R
    filter_upwards with z
    dsimp only [G]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (coefficient_bound _ _ _) (norm_nonneg _)
  have hl : ∀ᵐ z ∂volume, Tendsto (fun R => G R z) atTop
      (𝓝 ((fun z => f z * coefficient M u x) z)) := by
    filter_upwards with z
    have ht : Tendsto (fun R : ℝ => x + R⁻¹ • z) atTop (𝓝 x) := by
      simpa using! (tendsto_const_nhds (x := x)).add
        ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul (tendsto_const_nhds (x := z)))
    exact tendsto_const_nhds.mul ((h.coefficient_cont.tendsto x).comp ht)
  have he := tendsto_integral_filter_of_dominated_convergence _ hm hb hi hl
  rw [integral_mul_const,show (∫ z, f z) = 1 from unit_integral,one_mul] at he
  exact he

end Bochner
end TensorWightman.QFT.Last
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}

variable {f g : H4 → ℂ}
open scoped FourierTransform

lemma weighted_inversion [IsFiniteMeasure μ] (hf : Integrable f μ)
    (a : SchwartzMap H4 ℂ) :
    (∫ p, f p * a p ∂μ) =
      ∫ x, (∫ p, f p * mode x p ∂μ) * (FourierTransform.fourierCLE ℂ (SchwartzMap _ ℂ) a) x := by
  let b := FourierTransform.fourierCLE ℂ (SchwartzMap _ ℂ) a
  have inv (p : H4) : a p = ∫ x, mode x p * b x := by
    have he : (FourierTransform.fourierCLE ℂ (SchwartzMap _ ℂ)).symm b = a :=
      ContinuousLinearEquiv.symm_apply_apply _ _
    have h := congrArg (fun F : SchwartzMap H4 ℂ => F p) he
    change (FourierTransform.fourierCLE ℂ (SchwartzMap _ ℂ)).symm b p = a p at h
    rw [FourierTransform.fourierCLE_symm_apply,SchwartzMap.fourierInv_coe,Real.fourierInv_eq'] at h
    exact h.symm
  have hi : Integrable (uncurry fun p x => f p * mode x p * b x) (μ.prod volume) := by
    apply (hf.norm.mul_prod (b.integrable (μ := volume)).norm).mono'
    · have hc : Continuous (fun z : H4 × H4 => mode z.2 z.1) := by
        unfold mode
        exact Continuous.cexp (Continuous.mul
          (Complex.continuous_ofReal.comp (continuous_const.mul
            (continuous_snd.inner continuous_fst))) continuous_const)
      exact (hf.1.comp_fst.mul hc.aestronglyMeasurable).mul
        (b.continuous.comp continuous_snd).aestronglyMeasurable
    · filter_upwards with z
      change ‖f z.1 * mode z.2 z.1 * b z.2‖ ≤ ‖f z.1‖ * ‖b z.2‖
      simp only [norm_mul,mode,Complex.norm_exp_ofReal_mul_I,mul_one,le_refl]
  calc
    _ = ∫ p, ∫ x, f p * mode x p * b x ∂volume ∂μ := by
      apply integral_congr_ae
      filter_upwards with p
      simp only [mul_assoc,integral_const_mul,← inv]
    _ = ∫ x, ∫ p, f p * mode x p * b x ∂μ := integral_integral_swap hi
    _ = _ := by simp only [integral_mul_const,b]

theorem weighted_eq [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hf : Integrable f μ) (hg : Integrable g ν)
    (he : ∀ x, (∫ p, f p * wave x p ∂μ) = ∫ p, g p * wave x p ∂ν)
    (hS : MeasurableSet S) : (∫ p in S, f p ∂μ) = ∫ p in S, g p ∂ν := by
  have htest (a : SchwartzMap H4 ℂ) : (∫ p, f p * a p ∂μ) = ∫ p, g p * a p ∂ν := by
    rw [weighted_inversion hf,weighted_inversion hg]
    simp_rw [← wave_mode,he]
  have hU (U : Set H4) (hu : IsOpen U) : (∫ p in U, f p ∂μ) = ∫ p in U, g p ∂ν := by
    obtain ⟨a,ha,hc,hb,hl⟩ := approximate hu
    let b (n : ℕ) := testOfCompact (Complex.ofReal ∘ a n) (Complex.ofRealCLM.contDiff.comp (ha n))
      ((hc n).comp_left Complex.ofReal_zero)
    have ht {ρ : Measure H4} {k : H4 → ℂ} (hk : Integrable k ρ) :
        Tendsto (fun n => ∫ p, k p * b n p ∂ρ) atTop (𝓝 (∫ p in U, k p ∂ρ)) := by
      rw [← integral_indicator hu.measurableSet]
      apply tendsto_integral_of_dominated_convergence (fun x => ‖k x‖)
        (fun n => hk.1.mul (b n).continuous.aestronglyMeasurable) hk.norm
      · intro n
        filter_upwards with p
        change ‖k p * (a n p : ℂ)‖ ≤ ‖k p‖
        rw [norm_mul,Complex.norm_real]
        exact mul_le_of_le_one_right (norm_nonneg _) (hb _ _)
      · filter_upwards with p
        have t := (tendsto_const_nhds (x := k p)).mul (Complex.continuous_ofReal.continuousAt.tendsto.comp (hl p))
        by_cases hp : p ∈ U
        · simpa [hp,b,testOfCompact,comp_def] using! t
        · simpa [hp,b,testOfCompact,comp_def] using! t
    exact tendsto_nhds_unique ((ht hf).congr' (Eventually.of_forall fun n => htest (b n))) (ht hg)
  refine MeasurableSet.induction_on_open
    (C := fun B _ => (∫ p in B, f p ∂μ) = ∫ p in B, g p ∂ν) hU ?_ ?_ _ hS
  · intro A hA h
    have hh := hU _ isOpen_univ
    rw [Measure.restrict_univ,Measure.restrict_univ,← integral_add_compl hA hf,← integral_add_compl hA hg,h] at hh
    exact add_left_cancel hh
  · intro a hd ha ih
    rw [integral_iUnion ha hd hf.integrableOn,integral_iUnion ha hd hg.integrableOn]
    simp only [ih]

end TensorWightman.QFT.Last
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}

abbrev MomentumL2 (μ : Measure H4) := Lp ℂ 2 μ

variable [IsFiniteMeasure μ]

lemma wave_mem (μ : Measure H4) [IsFiniteMeasure μ] (x : H4) :
    MemLp (wave x) 2 μ :=
  (memLp_const (1:ℝ)).mono' (wave_fixed x).aestronglyMeasurable
    (ae_of_all _ fun p => (wave_norm x p).le)

def modeL (μ : Measure H4) [IsFiniteMeasure μ] (x : H4) : MomentumL2 μ :=
  (wave_mem μ x).toLp _

lemma mode_ae (μ : Measure H4) [IsFiniteMeasure μ] (x : H4) :
    ⇑(modeL μ x) =ᵐ[μ] wave x := (wave_mem μ x).coeFn_toLp

lemma mode_inner (x : H4) (f : MomentumL2 μ) :
    ⟪modeL μ x,f⟫_ℂ = ∫ p, f p * wave (-x) p ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mode_ae μ x] with p hp
  rw [RCLike.inner_apply,hp,wave_star,mul_comm]

lemma modes_gram (μ : Measure H4) [IsFiniteMeasure μ] (x y : H4) :
    ⟪modeL μ x,modeL μ y⟫_ℂ = charFun μ (-x+y) := by
  rw [mode_inner,charFun]
  apply integral_congr_ae
  filter_upwards [mode_ae μ y] with p hp
  rw [hp,mul_comm,← wave_add]
  rfl

theorem modes_total (μ : Measure H4) [IsFiniteMeasure μ] : Gram.Total (modeL μ) := by
  intro f h
  apply Lp.ext
  apply Filter.EventuallyEq.trans _ (Lp.coeFn_zero _ _ _).symm
  have hf := (Lp.memLp f).integrable (by norm_num)
  apply hf.ae_eq_zero_of_forall_setIntegral_eq_zero
  intro S hS _
  have h₀ : Integrable (fun _ => (0:ℂ)) μ := integrable_const _
  have h' (x : H4) : (∫ p, f p * wave x p ∂μ) = ∫ p, (0:ℂ) * wave x p ∂μ := by
    simpa only [mode_inner,neg_neg,zero_mul,integral_zero] using! h (-x)
  simpa using! weighted_eq hf h₀ h' hS

lemma gram_embed {X Y I : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace X] [CompleteSpace Y]
    {a : I → X} {b : I → Y}
    (h : ∀ i j, ⟪a i,a j⟫_ℂ = ⟪b i,b j⟫_ℂ) (ha : Gram.Total a) :
    ∃ W : X →ₗᵢ[ℂ] Y, ∀ i, W (a i) = b i := by
  have : CompleteSpace (Gram.graph a b) :=
    (Gram.generate a b).isClosed_topologicalClosure.completeSpace_coe
  let w := LinearIsometryEquiv.ofSurjective (Gram.left h)
    (Gram.onto (Gram.left h) ha (fun i => ⟨Gram.gen a b i,rfl⟩))
  refine ⟨(Gram.right h).comp w.symm.toLinearIsometry,fun i => ?_⟩
  change (Gram.right h) (w.symm (w (Gram.gen a b i))) = _
  rw [w.symm_apply_apply]
  rfl

theorem Law.isometry (h : Law M u μ) :
    ∃ W : MomentumL2 μ →ₗᵢ[ℂ] E, ∀ x, W (modeL μ x) = M.shift x u :=
  gram_embed (a := modeL μ) (b := fun x => M.shift x u)
    (fun x y => (modes_gram μ x y).trans (h.gram x y).symm) (modes_total μ)

def Law.W (h : Law M u μ) := h.isometry.choose

lemma Law.apply_mode (h : Law M u μ) (x : H4) :
    h.W (modeL μ x) = M.shift x u := h.isometry.choose_spec x

end TensorWightman.QFT.Last
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}

namespace Law
variable [IsFiniteMeasure μ] (h : Law M u μ)

def cross (v : E) : MomentumL2 μ :=
  ContinuousLinearMap.adjoint h.W.toContinuousLinearMap v

lemma cross_int (v : E) : Integrable (h.cross v) μ :=
  (Lp.memLp _).integrable (by norm_num)

lemma cross_wave (v : E) (x : H4) :
    (∫ p, h.cross v p * wave x p ∂μ) = ⟪u,M.shift x v⟫_ℂ := by
  have hh := mode_inner (-x) (h.cross v)
  rw [neg_neg] at hh
  rw [← hh,cross,ContinuousLinearMap.adjoint_inner_right]
  change ⟪h.W (modeL μ (-x)),v⟫_ℂ = _
  rw [h.apply_mode,M.move_shift,neg_neg]

lemma cross_reversed (v : E) (x : H4) :
    (∫ p, conj (h.cross v p) * wave x p ∂μ) = ⟪v,M.shift x u⟫_ℂ := by
  have hh := congrArg (starRingEnd ℂ) (h.cross_wave v (-x))
  rw [← integral_conj,inner_conj_symm,M.move_shift,neg_neg] at hh
  simpa only [map_mul,wave_star,neg_neg] using! hh

lemma cross_reversed_int (v : E) : Integrable (fun p => conj (h.cross v p)) μ :=
  (h.cross_int v).norm.mono'
    (Complex.continuous_conj.comp_aestronglyMeasurable (h.cross_int v).1)
    (ae_of_all _ fun _ => (RCLike.norm_conj _).le)

def cut (hS : MeasurableSet S) : E :=
  h.W (indicatorConstLp 2 hS (measure_ne_top μ S) (1:ℂ))

lemma cross_set (hS : MeasurableSet S) (v : E) :
    ⟪h.cut hS,v⟫_ℂ = ∫ p in S, h.cross v p ∂μ := by
  rw [cross,← L2.inner_indicatorConstLp_one hS (measure_ne_top μ S),
    ContinuousLinearMap.adjoint_inner_right]
  rfl

lemma symmetric [IsFiniteMeasure ν] (k : Law M v ν) (hS : MeasurableSet S) :
    ⟪h.cut hS,v⟫_ℂ = ⟪u,k.cut hS⟫_ℂ := by
  rw [h.cross_set,← inner_conj_symm u (k.cut hS),k.cross_set,← integral_conj]
  exact weighted_eq (h.cross_int v) (k.cross_reversed_int u)
    (fun x => (h.cross_wave v x).trans (k.cross_reversed u x).symm) hS

lemma cut_wave (hS : MeasurableSet S) (x : H4) :
    ⟪h.cut hS,M.shift x u⟫_ℂ = charFun (μ.restrict S) x := by
  rw [cut,← h.apply_mode,h.W.inner_map_map,L2.inner_indicatorConstLp_one]
  exact integral_congr_ae (ae_restrict_of_ae (mode_ae μ x))

lemma cut_diag (hS : MeasurableSet S) :
    ⟪u,h.cut hS⟫_ℂ = ((μ S).toReal : ℂ) := by
  rw [← h.symmetric h hS]
  have hh := h.cut_wave hS 0
  change _ = ∫ p in S, wave 0 p ∂μ at hh
  simpa [M.shift_zero,setIntegral_const] using! hh

lemma cut_norm (hS : MeasurableSet S) :
    ‖h.cut hS‖ ^ 2 = (μ S).toReal := by
  have hh : ⟪h.cut hS,h.cut hS⟫_ℂ = ((μ S).toReal : ℂ) := by
    rw [cut,h.W.inner_map_map,L2.inner_indicatorConstLp_one,
      integral_congr_ae (ae_restrict_of_ae indicatorConstLp_coeFn),
      setIntegral_indicator hS,inter_self,setIntegral_const,Measure.real,Complex.real_smul,mul_one]
  rw [inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow] at hh
  exact Complex.ofReal_inj.mp hh

end Law

end TensorWightman.QFT.Last
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}

lemma times_wave {f : H4 → ℂ} (hf : Integrable f μ) (x : H4) :
    Integrable (fun p => f p * wave x p) μ :=
  hf.norm.mono' (hf.1.mul (wave_fixed x).aestronglyMeasurable)
    (ae_of_all _ fun p => by simp only [norm_mul,wave_norm,mul_one,le_refl])

lemma char_star (μ : Measure H4) (x : H4) :
    conj (charFun μ x) = charFun μ (-x) := by
  change conj (∫ p, wave x p ∂μ) = ∫ p, wave (-x) p ∂μ
  rw [← integral_conj]
  simp only [wave_star]

namespace Law
variable [IsFiniteMeasure μ] (h : Law M u μ)

lemma cut_wave_right (hS : MeasurableSet S) (x : H4) :
    ⟪u,M.shift x (h.cut hS)⟫_ℂ = charFun (μ.restrict S) x := by
  have hh := congrArg (starRingEnd ℂ) (h.cut_wave hS (-x))
  rwa [inner_conj_symm,M.move_shift,neg_neg,char_star,neg_neg] at hh

lemma cross_translate (hS : MeasurableSet S) (v : E) (x : H4) :
    ⟪h.cut hS,M.shift x v⟫_ℂ = ∫ p in S, h.cross v p * wave x p ∂μ := by
  rw [h.cross_set]
  apply weighted_eq (h.cross_int _) (times_wave (h.cross_int _) _) _ hS
  intro y
  rw [h.cross_wave,← M.shift_add,add_comm,← h.cross_wave]
  simp_rw [wave_add,mul_assoc]

lemma restricted (hS : MeasurableSet S) : Law M (h.cut hS) (μ.restrict S) := by
  intro x
  have hx : Integrable (wave x) (μ.restrict S) :=
    (wave_mem _ x).integrable (by norm_num)
  rw [h.cross_set]
  have he : (∫ p in S, h.cross (M.shift x (h.cut hS)) p ∂μ) =
      ∫ p in S, wave x p ∂μ.restrict S := by
    apply weighted_eq (h.cross_int _) hx _ hS
    intro y
    rw [h.cross_wave,← M.shift_add,h.cut_wave_right,add_comm]
    simp_rw [← wave_add]
    rfl
  rw [he,Measure.restrict_restrict hS,inter_self]
  rfl

lemma cut_inter (hS : MeasurableSet S) (hT : MeasurableSet T) :
    (h.restricted hT).cut hS = h.cut (hS.inter hT) := by
  apply ext_inner_right ℂ
  intro v
  rw [(h.restricted hT).cross_set,h.cross_set,← Measure.restrict_restrict hS]
  apply weighted_eq ((h.restricted hT).cross_int _) (h.cross_int v).restrict _ hS
  intro x
  rw [(h.restricted hT).cross_wave,h.cross_translate]

lemma cut_univ : h.cut MeasurableSet.univ = u := by
  apply ext_inner_right ℂ
  intro v
  rw [h.cross_set,Measure.restrict_univ]
  simpa only [wave_zero,mul_one,M.shift_zero] using! h.cross_wave v 0

lemma cut_empty : h.cut MeasurableSet.empty = 0 := by
  apply ext_inner_right ℂ
  intro v
  rw [h.cross_set,setIntegral_empty,inner_zero_left]

end Law

end TensorWightman.QFT.Last
end
end
