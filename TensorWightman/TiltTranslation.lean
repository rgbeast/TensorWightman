module

public import TensorWightman.TiltDecay
public import TensorWightman.ForwardUniqueness

@[expose] public section

/-!
# Real translations and compact tests in the suffix momenta

The chart, spatial lowering and Fourier signs are exactly the ones
used in the construction of the forward transform.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real

namespace TensorWightman.QFT.Forward
open Profile Tube JointVacuum
open Scalar.TimeFirst (transport Test)
open Tilt (tilt down Strict)

variable {n : ℕ}

def fromSuffix (n : ℕ) : RawTest n →L[ℂ] Test n :=
  (transport n).symm.toContinuousLinearMap.comp
    ((toPosition n).toContinuousLinearMap.comp ((Lists.pull n).comp (Wightman.System.flip n)))

def suffix (f : Test n) := toRelative (transport n f)

lemma suffix_inverse (φ : RawTest n) : suffix (fromSuffix n φ) = φ := by
  change toRelative (transport n ((transport n).symm
    (toPosition n (Lists.pull n (Wightman.System.flip n φ))))) = φ
  rw [(transport n).apply_symm_apply,toRelative,momentum_position,Lists.push_pull,
    Wightman.System.flip_flip]

lemma fromSuffix_inverse (f : Test n) : fromSuffix n (suffix f) = f := by
  change (transport n).symm (toPosition n
    (Lists.pull n (Wightman.System.flip n (toRelative (transport n f))))) = f
  rw [relative_step_two,position_momentum,(transport n).symm_apply_apply]

lemma suffix_injective (n : ℕ) : Injective (@suffix n) :=
  LeftInverse.injective fromSuffix_inverse

lemma suffix_read (T : Functional n) (φ : RawTest n) :
    T (transport n (fromSuffix n φ)) = relative T φ := by
  rw [← suffix_inverse φ]
  rw [fromSuffix_inverse,suffix,relative_read]

theorem suffix_translate (f : Test n) (y : RealPoints n) (t : ℝ) (p : Points n) :
    suffix (translateTest (t • y) f) p =
      suffix f p * Complex.exp (t * phase n y p) := by
  rw [suffix,suffix,← transform_phase,← transform_phase,← integral_mul_const,
    ← integral_add_right_eq_self
      (fun x => translateTest (t • y) f x * Complex.exp (phase n x p)) (t • y)]
  apply integral_congr_ae
  filter_upwards with x
  rw [translateTest_apply,add_sub_cancel_right,map_add,_root_.map_smul,
    add_apply,smul_apply,Complex.real_smul,
    Complex.exp_add,mul_assoc]

lemma suffix_tilt {φ : RawTest n} {y : RealPoints n} (h : Strict (phase n y) φ)
    {a : ℝ} (ha : 0 < a) (t : ℝ) :
    translateTest (t • y) (fromSuffix n (tilt (phase n y) φ (down a))) =
      fromSuffix n (tilt (phase n y) φ (t + down a)) := by
  apply suffix_injective n
  apply SchwartzMap.ext
  intro p
  rw [suffix_translate,suffix_inverse,suffix_inverse,h.apply (by rw [Tilt.down_im]; exact neg_neg_of_pos ha),
    h.apply (by simp [Tilt.down_im,ha]),mul_assoc,← Complex.exp_add,add_mul,add_comm]

lemma strip_eq {s a : ℝ} (hs : 0 < s) (ha : 0 < a) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | -s < z.im})
    (hg : DifferentiableOn ℂ g {z : ℂ | z.im < a})
    (he : ∀ t : ℝ, f t = g t) {z : ℂ} (hz : -s < z.im) (hz' : z.im < a) : f z = g z := by
  let U := {z : ℂ | -s < z.im} ∩ {z : ℂ | z.im < a}
  have ho : IsOpen U := (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)
  have hc : Convex ℝ U := (convex_Ioo (-s) a).linear_preimage Complex.imLm
  have h0 : (0:ℂ) ∈ U := ⟨neg_lt_zero.mpr hs,ha⟩
  have hh := ((hf.mono (show U ⊆ _ from inter_subset_left)).sub
    (hg.mono (show U ⊆ _ from inter_subset_right))).analyticOnNhd ho
  have hb : AnalyticOnNhd ℂ (fun _ : ℂ => (0:ℂ)) U := fun _ _ => analyticAt_const
  exact sub_eq_zero.mp (hh.eqOn_of_preconnected_of_frequently_eq hb hc.isPreconnected h0
    (real_accumulation (f := fun z => f z - g z) (fun t => sub_eq_zero.mpr (he t)))
    (show z ∈ U from ⟨hz,hz'⟩))

end TensorWightman.QFT.Forward
