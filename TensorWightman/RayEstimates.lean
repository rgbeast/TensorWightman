module

public import TensorWightman.BoundaryPowers
public import TensorWightman.ForwardRates

@[expose] public section

/-!
# A common estimate along one ray

A uniform polynomial bound in the real coordinates and in the
reciprocal height implies a uniform limit estimate for every fixed
Schwartz test. The polynomial orders may depend on the ray.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real

namespace TensorWightman.QFT.Forward
open Profile Tube JointVacuum
open Scalar.TimeFirst (transport Test)

variable {n : ℕ} {J : Set (Fin n)} {I : Type} {A : I → Functional n}
    {G : I → ComplexPoints n → ℂ} {y : RealPoints n}

def RayBound (G : I → ComplexPoints n → ℂ) (y : RealPoints n) : Prop :=
  ∃ C : ℝ, ∃ N M : ℕ, 0 < C ∧ ∀ i s, 0 < s → s ≤ 1 → ∀ x,
    ‖G i (point x (s • y))‖ ≤ C / s^N * (1 + ‖x‖)^M

lemma scaled_bound {B s c : ℝ} (hs : 0 < s) (hu : s ≤ 1) (hc : 0 < c)
    {u : RealPoints n} (hb : ‖u‖ ≤ B) (x : RealPoints n) :
    1 + ‖point x u‖ + (s*c)⁻¹ ≤ (1+B+c⁻¹) / s * (1+‖x‖) := by
  rw [mul_inv_rev,← div_eq_mul_inv,div_mul_eq_mul_div,add_div' _ _ _ hs.ne']
  apply div_le_div_of_nonneg_right _ hs.le
  have h1 := mul_le_of_le_one_right (show 0 ≤ 1 + ‖point x u‖ by positivity) hu
  have h2 := (point_norm x u).trans (add_le_add_right hb _)
  have hB := (norm_nonneg u).trans hb
  nlinarith [mul_nonneg hB (norm_nonneg x),mul_nonneg (inv_nonneg.mpr hc.le) (norm_nonneg x)]

theorem ray_of_estimate {C : ℝ} {N : ℕ} (hC : 0 < C) (he : ∀ i, Estimate J (A i) C N)
    (hy : y ∈ Directions J) : RayBound (fun i => kernel J (A i)) y := by
  obtain ⟨c,hc,hc',hm⟩ := margin_exists hy
  refine ⟨C * (1+‖y‖+c⁻¹)^N,N,N,by positivity,fun i s hs hu x => ?_⟩
  have ha : Margin J (s*c) (imagPart (point x (s • y))) := by
    rw [imag_point]
    intro j hj
    rw [margin_smul hs.le]
    exact mul_le_mul_of_nonneg_left (hm j hj) hs.le
  have hb : ‖s • y‖ ≤ ‖y‖ := by
    rw [norm_smul,Real.norm_of_nonneg hs.le]
    exact mul_le_of_le_one_left (norm_nonneg _) hu
  apply (he i _ (mul_pos hs hc) ((mul_le_of_le_one_left hc.le hu).trans hc') _ ha).trans
  rw [mul_div_assoc,mul_assoc,← div_pow,← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (scaled_bound hs hu hc hb x) _) hC.le

theorem RayBound.growth (h : RayBound G y) :
    ∃ N, BoundaryPowers.Growth (fun i => evaluate (G i) y) N := by
  obtain ⟨C,N,M,hC,hb⟩ := h
  refine ⟨N,fun f => ?_⟩
  have hp : 0 ≤ ∫ x, Schwartz.weighted M f x :=
    integral_nonneg (Schwartz.weighted_nonneg M f)
  refine ⟨C * ∫ x, Schwartz.weighted M f x,mul_nonneg hC.le hp,fun i s hs hu => ?_⟩
  rw [mul_div_right_comm]
  exact Schwartz.polynomial_norm volume (g := fun x => G i (point x (s • y))) (hb i s hs hu) f

theorem family_equation (ha : ∀ i, Regular J (G i)) (hy : y ∈ Directions J) :
    BoundaryPowers.Equation (fun i => evaluate (G i) y) (along y) :=
  fun i f _ hs => (ha i).derivative hy f hs

theorem RayBound.limits (h : RayBound G y) (ha : ∀ i, Regular J (G i))
    (hy : y ∈ Directions J) (i : I) (f : Test n) :
    ∃ z, Tendsto (evaluate (G i) y f) (𝓝[>] 0) (𝓝 z) := by
  obtain ⟨_,hb⟩ := h.growth
  exact hb.limits (family_equation ha hy) i f

theorem RayBound.bounded (h : RayBound G y) (ha : ∀ i, Regular J (G i))
    (hy : y ∈ Directions J) (f : Test n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i s, 0 < s → s ≤ 1 → ‖evaluate (G i) y f s‖ ≤ B := by
  obtain ⟨_,hb⟩ := h.growth
  simpa only [pow_zero,div_one] using! hb.bounded (family_equation ha hy) f

theorem RayBound.error (h : RayBound G y) (ha : ∀ i, Regular J (G i))
    (hy : y ∈ Directions J) (f : Test n) {b : I → ℂ}
    (hw : ∀ i, Tendsto (evaluate (G i) y f) (𝓝[>] 0) (𝓝 (b i))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i t, 0 < t → t ≤ 1 → ‖evaluate (G i) y f t - b i‖ ≤ C * t := by
  obtain ⟨_,hb⟩ := h.growth
  exact hb.error (family_equation ha hy) f hw

theorem RayBound.boundaries (h : RayBound G y) (ha : ∀ i, Extension J (A i) (G i))
    (hy : y ∈ Directions J) : ∀ f, Schwartz.BoundedAt A f := by
  intro F
  obtain ⟨f,rfl⟩ := (transport n).surjective F
  obtain ⟨B,_,hb⟩ := h.bounded (fun i => (ha i).regular) hy f
  exact ⟨B,fun i => le_of_tendsto ((ha i).boundary f y hy).norm
    (BoundaryPowers.small_heights.mono fun s hs => hb i s hs.1 hs.2)⟩

end TensorWightman.QFT.Forward
