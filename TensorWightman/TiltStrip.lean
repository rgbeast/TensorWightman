module

public import TensorWightman.TiltTranslation

@[expose] public section

/-!
# Propagation in a strip between two positive heights

Both functions are holomorphic across the real axis of the strip.
Real translation identifies them there. This argument uses no
boundary continuity of the unsmeared kernel.
-/

noncomputable section
open Set Function Filter Topology
open scoped Real

namespace TensorWightman.QFT.Forward
open Profile Tube JointVacuum
open Scalar.TimeFirst (transport Test)
open Tilt (tilt down Strict)

variable {n : ℕ} {J : Set (Fin n)} {G : ComplexPoints n → ℂ}
    {φ : RawTest n} {y : RealPoints n}

lemma smear_translate_real (G : ComplexPoints n → ℂ) (y : RealPoints n)
    (f : Test n) (s t : ℝ) :
    smearRay G y f (t + s * Complex.I) = evaluate G y (translateTest (t • y) f) s := by
  rw [smearRay_translate]
  simp [evaluate]

theorem Regular.strip (h : Regular J G) (hy : y ∈ Directions J)
    (hp : Strict (phase n y) φ) {s a : ℝ} (hs : 0 < s) (ha : 0 < a) {t : ℝ}
    (ht : -s < t) (ht' : t < a) :
    evaluate G y (fromSuffix n (tilt (phase n y) φ (down a))) (s+t) =
      evaluate G y (fromSuffix n (tilt (phase n y) φ (down (a-t)))) s := by
  let f := fromSuffix n (tilt (phase n y) φ (down a))
  obtain ⟨A,hA⟩ := h.density (directions_smul hy hs)
  let W := A.comp (fromSuffix n)
  let g := fun z : ℂ => smearRay G y f (z + s * Complex.I)
  let u := fun z : ℂ => W (tilt (phase n y) φ (z + down a))
  have hg : DifferentiableOn ℂ g {z : ℂ | -s < z.im} := by
    apply (h.smear hy f).comp (differentiable_id.add_const _).differentiableOn
    intro z hz
    change 0 < (z + s * Complex.I).im
    simpa using! neg_lt_iff_pos_add.mp (show -s < z.im from hz)
  have hu : DifferentiableOn ℂ u {z : ℂ | z.im < a} := by
    intro z hz
    have he : (z + down a).im < 0 := by
      rw [Complex.add_im,Tilt.down_im,← sub_eq_add_neg]
      exact sub_neg.mpr hz
    have hd := (hp.analytic W he).differentiableAt
    exact (hd.comp z (differentiableAt_id.add_const (down a))).differentiableWithinAt
  have e (r : ℝ) : g r = u r := by
    dsimp only [g,u,f,W,ContinuousLinearMap.comp_apply]
    rw [smear_translate_real,suffix_tilt hp ha,hA]
    rfl
  have hk := strip_eq hs ha hg hu e (z := t * Complex.I) (by simpa) (by simpa)
  have et : (t:ℂ) * Complex.I + s * Complex.I = ((s+t : ℝ) : ℂ) * Complex.I := by
    rw [Complex.ofReal_add,add_mul,add_comm]
  have ea : (t:ℂ) * Complex.I + down a = down (a-t) := by
    rw [down,down,Complex.ofReal_sub]
    ring
  dsimp only [g,u,W,ContinuousLinearMap.comp_apply] at hk
  rw [et,ea,smear_imaginary,hA] at hk
  exact hk

theorem Regular.slide (h : Regular J G) (hy : y ∈ Directions J)
    (hp : Strict (phase n y) φ) {s a : ℝ} (hs : 0 < s) (ha : 1 ≤ a) :
    evaluate G y (fromSuffix n (tilt (phase n y) φ (down a))) (s+(a-1)) =
      evaluate G y (fromSuffix n (tilt (phase n y) φ (-Complex.I))) s := by
  have e := h.strip hy hp hs (zero_lt_one.trans_le ha) (t := a-1) (by linarith) (by linarith)
  simpa only [sub_sub_cancel,Tilt.down,Complex.ofReal_one,one_mul] using! e

end TensorWightman.QFT.Forward
