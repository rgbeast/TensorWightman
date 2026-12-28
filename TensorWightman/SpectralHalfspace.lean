module

public import TensorWightman.TiltStrip
public import TensorWightman.RayBoundary

@[expose] public section

/-!
# A large-height bound forces half-space support

Fix one allowed imaginary direction. A polynomial bound as its
height tends to infinity kills every test on the growing side.
Only the trace on this same ray is needed.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real

namespace TensorWightman.QFT.Forward
open Profile Tube JointVacuum
open Scalar.TimeFirst (transport Test)
open Tilt (tilt down Strict)

variable {n : ℕ} {J : Set (Fin n)} {G : ComplexPoints n → ℂ}
    {φ : RawTest n} {y : RealPoints n} {T : Functional n}

def FarBound (G : ComplexPoints n → ℂ) (y : RealPoints n) : Prop :=
  ∃ C : ℝ, ∃ N M : ℕ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → ∀ x,
    ‖G (point x (t • y))‖ ≤ C * t^N * (1 + ‖x‖)^M

lemma finite_seminorm (n : ℕ) (s : Finset (ℕ × ℕ)) :
    Continuous (fun f : Test n => (s.sup (schwartzSeminormFamily ℂ (RealPoints n) ℂ)) f) := by
  induction s using Finset.induction_on with
  | empty => simp; exact continuous_const
  | @insert i s _ ih =>
    rw [Finset.sup_insert]
    exact ((schwartz_withSeminorms ℂ (RealPoints n) ℂ).continuous_seminorm i).max ih

lemma FarBound.smeared (h : FarBound G y) :
    ∃ p : Seminorm ℂ (Test n), Continuous p ∧ ∃ C : ℝ, ∃ N : ℕ,
      ∀ t : ℝ, 1 ≤ t → ∀ a, 1 ≤ a → a ≤ t → ∀ f : Test n,
        ‖evaluate G y f a‖ ≤ C * p (((t^N : ℝ) : ℂ) • f) := by
  obtain ⟨C,N,M,hC,hb⟩ := h
  obtain ⟨s,B,_,hi⟩ := Schwartz.weighted_bound (volume : Measure (RealPoints n)) M
  let p := s.sup (schwartzSeminormFamily ℂ (RealPoints n) ℂ)
  refine ⟨p,finite_seminorm n s,C*B,N,fun t ht a ha he f => ?_⟩
  have hp := zero_le_one.trans ht
  rw [map_smul_eq_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg hp _)]
  apply (Schwartz.polynomial_norm volume (g := fun x => G (point x (a • y))) (hb a ha) f).trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans ha) he N) hC.le)
    (hi f).2 (integral_nonneg (Schwartz.weighted_nonneg _ _)) (by positivity)).trans
  exact le_of_eq (by dsimp only [p];ring)

theorem FarBound.vanish (h : FarBound G y) (hg : Regular J G) (hy : y ∈ Directions J)
    (hp : Strict (phase n y) φ) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    evaluate G y (fromSuffix n φ) s = 0 := by
  obtain ⟨g,hg',rfl⟩ := hp.undo
  obtain ⟨p,hp,C,N,hb⟩ := h.smeared
  have ht : Tendsto (fun t : ℝ => C *
      p (((t^N : ℝ) : ℂ) • fromSuffix n (tilt (phase n y) g (down t)))) atTop (𝓝 0) := by
    have hd := (hp.tendsto _).comp (((fromSuffix n).continuous.tendsto _).comp (hg'.decay N))
    simpa only [Function.comp_def,_root_.map_smul,map_zero,mul_zero] using! hd.const_mul C
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
  have hu : 1 ≤ t := by linarith
  rw [← hg.slide hy hg' hs hu]
  exact hb t hu _ (by linarith) (by linarith) _

def halfspace (y : RealPoints n) : Set (Points n) := {p | (height n y p).re ≤ 0}

lemma halfspace_closed (y : RealPoints n) : IsClosed (halfspace y) :=
  isClosed_le (Complex.continuous_re.comp (height n y).continuous) continuous_const

theorem FarBound.vanish_trace (h : FarBound G y) (hg : Regular J G) (hy : y ∈ Directions J)
    (ht : FullTrace G y T) (hp : Strict (phase n y) φ) :
    relative T φ = 0 := by
  have e := ht (fromSuffix n φ)
  rw [suffix_read] at e
  exact tendsto_nhds_unique e (tendsto_const_nhds.congr'
    (BoundaryPowers.small_heights.mono fun _ hs => (h.vanish hg hy hp hs.1 hs.2).symm))

theorem FarBound.scaled (h : FarBound G y) {b : ℝ} (hb : 1 ≤ b) :
    FarBound G (b • y) := by
  obtain ⟨C,N,M,hC,h⟩ := h
  refine ⟨C * b^N,N,M,by positivity,fun t ht x => ?_⟩
  rw [smul_smul,mul_comm t b,mul_assoc C,← mul_pow]
  exact h _ (one_le_mul_of_one_le_of_one_le hb ht) _

theorem FullTrace.scaled (h : FullTrace G y T) {b : ℝ} (hb : 0 < b) :
    FullTrace G (b • y) T := by
  intro f
  have ht : Tendsto (fun t : ℝ => t*b) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,eventually_mem_nhdsWithin.mono fun t ht =>
      mul_pos ht hb⟩
    simpa [ContinuousWithinAt] using! (continuous_id.mul continuous_const).continuousWithinAt
      (s := Ioi (0:ℝ)) (x := 0) (f := fun t => t*b)
  exact ((h f).comp ht).congr' (Eventually.of_forall fun t => by simp [evaluate,smul_smul])

lemma strict_scale {f : RawTest n} (hf : HasCompactSupport ⇑f)
    (hz : ∀ p ∈ halfspace y, ⇑f =ᶠ[𝓝 p] 0) :
    ∃ b : ℝ, 1 ≤ b ∧ Strict (phase n (b • y)) f := by
  rcases (tsupport ⇑f).eq_empty_or_nonempty with he|he
  · exact ⟨1,le_rfl,hf,phase_pure _,fun p hp => by simp [he] at hp⟩
  let u (p : Points n) := (height n y p).re
  have h0 (p) (hp : p ∈ tsupport ⇑f) : 0 < u p := by
    exact lt_of_not_ge fun e => (notMem_tsupport_iff_eventuallyEq.mpr (hz p e)) hp
  obtain ⟨p,hp,hm⟩ := (show IsCompact (tsupport ⇑f) from hf).exists_isMinOn he
    (show Continuous u from Complex.continuous_re.comp (height n y).continuous).continuousOn
  let b := max 1 (u p)⁻¹
  have hb : 1 ≤ b := le_max_left _ _
  have hb0 := zero_lt_one.trans_le hb
  refine ⟨b,hb,hf,phase_pure _,fun q hq => ?_⟩
  change 1 ≤ (height n (b • y) q).re
  rw [_root_.map_smul,smul_apply,Complex.real_smul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hl := mul_le_mul (show (u p)⁻¹ ≤ b from le_max_right _ _)
    (show u p ≤ u q from hm hq) (h0 _ hp).le hb0.le
  rwa [inv_mul_cancel₀ (h0 _ hp).ne'] at hl

theorem FarBound.halfspace_support (h : FarBound G y) (hg : Regular J G)
    (hy : y ∈ Directions J) (ht : FullTrace G y T) :
    Carriers.OnCompact (halfspace y) (relative T) := by
  intro f hf hz
  obtain ⟨_,hb,hs⟩ := strict_scale hf hz
  have hb0 := zero_lt_one.trans_le hb
  exact (h.scaled hb).vanish_trace hg (directions_smul hy hb0) (ht.scaled hb0) hs

end TensorWightman.QFT.Forward
