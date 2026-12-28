module

public import TensorWightman.ForwardSmear
public import TensorWightman.PolynomialDensity
public import TensorWightman.SchwartzRate

@[expose] public section

/-!
# The distributional Cauchy–Riemann equation along a ray

Horizontal polynomial bounds on compact sets of heights suffice.
The order is allowed to depend on the compact set. Translation of a
test gives the real derivative. Holomorphy then gives the vertical
derivative without any a priori estimate at the boundary.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real

namespace TensorWightman.QFT.Forward
open Profile Tube JointVacuum
open Scalar.TimeFirst (chart transport Test)

/-- Volume on a tuple of time-first events is the iterated product Haar measure. -/
scoped instance realPointsHaar (n : ℕ) :
    Measure.IsAddHaarMeasure (volume : Measure (RealPoints n)) :=
  Measure.pi.isAddHaarMeasure (fun _ : Fin n => (volume : Measure Scalar.TimeFirst.Point))

variable {n : ℕ} {J : Set (Fin n)} {G : ComplexPoints n → ℂ} {y : RealPoints n}
    {T : Functional n}

structure Regular (J : Set (Fin n)) (G : ComplexPoints n → ℂ) : Prop where
  holomorphic : DifferentiableOn ℂ G (domain J)
  growth : ∀ K : Set (RealPoints n), IsCompact K → K ⊆ Directions J →
    ∃ C : ℝ, ∃ N : ℕ, 0 < C ∧ ∀ x y : RealPoints n, y ∈ K → ‖G (point x y)‖ ≤ C * (1 + ‖x‖)^N

theorem Extension.regular (h : Extension J T G) : Regular J G := by
  refine ⟨h.holomorphic,fun K hk he => ?_⟩
  obtain ⟨N,hN⟩ := h.growth
  obtain ⟨C,hC,h⟩ := hN _ hk he
  exact ⟨C,N,hC,h⟩

theorem Regular.smear (h : Regular J G) (hy : y ∈ Directions J) (f : Test n) :
    DifferentiableOn ℂ (smearRay G y f) Reeh.upper := by
  refine holomorphic_integral volume (F := fun w x => G (ray x y w) * f x)
    Reeh.open_upper ?_ ?_ ?_
  · intro w hw
    exact (h.holomorphic.continuousOn.comp_continuous
      ((ray_continuous y).comp (continuous_const.prodMk continuous_id))
      (fun _ => ray_mem _ hy hw)).mul f.continuous
  · intro x
    exact (h.holomorphic.comp (ray_differentiable x y).differentiableOn
      (fun _ hw => ray_mem _ hy hw)).mul_const _
  intro K hK hk
  have him : Continuous (fun z : ℂ => z.im • y) := Complex.continuous_im.smul continuous_const
  have hre : Continuous (fun z : ℂ => z.re • y) := Complex.continuous_re.smul continuous_const
  obtain ⟨C,N,hC,hb⟩ := h.growth _ (hK.image him) (image_subset_iff.mpr fun _ hz =>
    directions_smul hy (hk hz))
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hre.continuousOn
  refine ⟨_,(Schwartz.weighted_integrable volume N f).const_mul (C * (1 + |B|)^N),
    fun w hw x => ?_⟩
  simp only [ray_eq]
  apply Schwartz.weighted_majorant (g := fun a => G (point (a + w.re • y) (w.im • y))) _ f x
  intro a
  apply (hb _ _ (mem_image_of_mem _ hw)).trans
  rw [mul_assoc,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply pow_le_pow_left₀ (by positivity)
  have hw' := (hB w hw).trans (le_abs_self B)
  nlinarith [norm_add_le a (w.re • y),mul_nonneg (abs_nonneg B) (norm_nonneg a)]

theorem Regular.density (h : Regular J G) (hy : y ∈ Directions J) :
    ∃ A : Test n →L[ℂ] ℂ, ∀ f : Test n, A f = ∫ x, G (point x y) * f x := by
  obtain ⟨C,N,hC,hb⟩ := h.growth _ (isCompact_singleton (x := y)) (singleton_subset_iff.mpr hy)
  exact ⟨Schwartz.density volume (slice_continuous h.holomorphic.continuousOn hy) hC.le
    (fun x => hb x y (mem_singleton y)),fun _ => rfl⟩

def along (y : RealPoints n) (f : Test n) : Test n :=
  (transport n).symm (rate ((chart n).symm y) (transport n f))

lemma pull_shift (f : Test n) (y : RealPoints n) (t : ℝ) :
    (transport n).symm (translateTest (t • (chart n).symm y) (transport n f)) =
      translateTest (t • y) f := by
  apply SchwartzMap.ext
  intro x
  change f (chart n ((chart n).symm x - t • (chart n).symm y)) = f (x - t • y)
  rw [map_sub,_root_.map_smul,(chart n).apply_symm_apply,(chart n).apply_symm_apply]

lemma rate_at_zero (A : Test n →L[ℂ] ℂ) (y : RealPoints n) (f : Test n) :
    HasDerivAt (fun t : ℝ => A (translateTest (t • y) f)) (A (along y f)) 0 := by
  let B := A.comp (transport n).symm.toContinuousLinearMap
  have h := strong_rate (transport n f) ((chart n).symm y) B 0
  have e (F : JointTest n) : translateTest 0 F = F :=
    SchwartzMap.ext fun x => by rw [translateTest_apply,sub_zero]
  rw [zero_smul,e] at h
  apply h.congr_of_eventuallyEq
  filter_upwards with t
  rw [← pull_shift]
  rfl

def evaluate (G : ComplexPoints n → ℂ) (y : RealPoints n) (f : Test n) (s : ℝ) :=
  ∫ x, G (point x (s • y)) * f x

lemma smear_imaginary (G : ComplexPoints n → ℂ) (y : RealPoints n) (f : Test n) (s : ℝ) :
    smearRay G y f (s * Complex.I) = evaluate G y f s := by
  simp only [smearRay,ray_eq,Complex.mul_I_re,Complex.ofReal_im,neg_zero,zero_smul,add_zero,
    Complex.mul_I_im,Complex.ofReal_re,evaluate]

theorem Regular.derivative (h : Regular J G) (hy : y ∈ Directions J) (f : Test n)
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt (evaluate G y f) (evaluate G y (along y f) s * Complex.I) s := by
  let g := smearRay G y f
  let z := (s:ℂ) * Complex.I
  have hz : z ∈ Reeh.upper := by simpa [z,Reeh.upper]
  have hd := ((h.smear hy f).differentiableAt (Reeh.open_upper.mem_nhds hz)).hasDerivAt
  obtain ⟨A,hA⟩ := h.density (directions_smul hy hs)
  have he : deriv g z = A (along y f) := by
    have h0 : HasDerivAt g (deriv g z) (z + ↑(0:ℝ)) := by simpa only [Complex.ofReal_zero,add_zero] using! hd
    apply (h0.comp_const_add z (↑(0:ℝ))).comp_ofReal.unique
    apply (rate_at_zero A y f).congr_of_eventuallyEq
    filter_upwards with t
    rw [hA]
    change smearRay G y f (z + t) = _
    rw [smearRay_translate]
    simp [z]
  have hd' : HasDerivAt g (evaluate G y (along y f) s) z := by
    rw [hA] at he
    rw [← show deriv g z = evaluate G y (along y f) s from he]
    exact hd
  have hc := (hd'.comp (s:ℂ) ((hasDerivAt_id' (s:ℂ)).mul_const Complex.I)).comp_ofReal
  simpa only [Function.comp_apply,one_mul,g,smear_imaginary] using! hc

end TensorWightman.QFT.Forward
