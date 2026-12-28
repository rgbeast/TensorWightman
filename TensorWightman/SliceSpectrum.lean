module

public import TensorWightman.ForwardSpectrum

@[expose] public section

/-!
# Spectral support on all interior slices

Vanishing of a smeared function on one horizontal slice propagates
to every higher slice by holomorphy. We start on a sufficiently
small multiple of the ray where the bound at infinity is known.
-/

noncomputable section
open Set Function Filter Topology

namespace TensorWightman.QFT.Forward
open Profile Tube JointVacuum
open Scalar.TimeFirst (transport Test)
open Tilt (Strict)

variable {n : ℕ} {J : Set (Fin n)} {G : ComplexPoints n → ℂ}
    {v y w : RealPoints n} {φ : RawTest n} {T : Functional n}

lemma small_sub (hv : v ∈ Directions J) (w : RealPoints n) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ v - t • w ∈ Directions J := by
  have ht : Tendsto (fun t : ℝ => v - t • w) (𝓝[>] 0) (𝓝 v) := by
    simpa [ContinuousWithinAt] using! (continuous_const.sub
      (continuous_id.smul continuous_const)).continuousWithinAt
      (x := 0) (s := Ioi (0:ℝ)) (f := fun t => v - t • w)
  obtain ⟨t,⟨ht,ht'⟩,he⟩ := (BoundaryPowers.small_heights.and
    (ht.eventually ((directions_open J).eventually_mem hv))).exists
  exact ⟨t,ht,ht',he⟩

theorem Regular.propagate (h : Regular J G) (hv : v ∈ Directions J) (hw : w ∈ Directions J)
    (f : Test n) (he : ∀ t : ℝ, pairing G (translateTest (t • w) f) v = 0) :
    pairing G f (w + v) = 0 := by
  obtain ⟨a,ha,_,ha'⟩ := small_sub hv w
  let H := liftHeight G (v - a • w)
  let g := fun z : ℂ => smearRay H w f (z + a * Complex.I)
  have hg : DifferentiableOn ℂ g {z : ℂ | -a < z.im} := by
    apply ((h.lift ha').smear hw f).comp (differentiable_id.add_const _).differentiableOn
    intro z hz
    change 0 < (z + a * Complex.I).im
    simpa using! neg_lt_iff_pos_add.mp (show -a < z.im from hz)
  have hz (t : ℝ) : g t = 0 := by
    dsimp only [g,H]
    rw [smear_translate_real,evaluate_lift,add_sub_cancel,he]
  have e := strip_eq ha (show (0:ℝ) < 2 by norm_num) hg
    (differentiableOn_const (c := (0:ℂ))) hz (z := Complex.I)
    (by simp; linarith) (by norm_num)
  dsimp only [g,H] at e
  rw [show Complex.I + a * Complex.I = ((1+a : ℝ) : ℂ) * Complex.I by push_cast; ring,
    smear_imaginary,evaluate_lift,add_smul,one_smul,add_assoc,add_sub_cancel] at e
  exact e

lemma translated_strict (hp : Strict (phase n y) φ) (w : RealPoints n) (t : ℝ) :
    Strict (phase n y) (suffix (translateTest (t • w) (fromSuffix n φ))) := by
  let ψ := suffix (translateTest (t • w) (fromSuffix n φ))
  have hs : tsupport ⇑ψ ⊆ tsupport ⇑φ := by
    apply closure_mono
    intro p hp
    change ψ p ≠ 0 at hp
    intro e
    exact hp (by dsimp only [ψ]; rw [suffix_translate,suffix_inverse,e,zero_mul])
  exact ⟨(show IsCompact (tsupport ⇑φ) from hp.compact).of_isClosed_subset
    (isClosed_tsupport _) hs,hp.pure,fun p h => hp.lower p (hs h)⟩

theorem FarBound.slice (h : FarBound G y) (hg : Regular J G) (hy : y ∈ Directions J)
    (hp : Strict (phase n y) φ) (hv : v ∈ Directions J) :
    pairing G (fromSuffix n φ) v = 0 := by
  obtain ⟨s,hs,hs',hw⟩ := small_sub hv y
  have he (t : ℝ) :
      pairing G (translateTest (t • (v - s • y)) (fromSuffix n φ)) (s • y) = 0 := by
    have e := h.vanish hg hy (translated_strict hp (v - s • y) t) hs hs'
    rw [fromSuffix_inverse] at e
    exact e
  simpa only [sub_add_cancel] using! hg.propagate (directions_smul hy hs) hw (fromSuffix n φ) he

theorem FarBound.support_from_ray (h : FarBound G y) (hg : Regular J G)
    (hy : y ∈ Directions J) (hv : v ∈ Directions J) (ht : FullTrace G v T) :
    Carriers.OnCompact (halfspace y) (relative T) := by
  intro f hf hz
  obtain ⟨_,hb,hs⟩ := strict_scale hf hz
  have e := ht (fromSuffix n f)
  rw [suffix_read] at e
  refine tendsto_nhds_unique e (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ((h.scaled hb).slice hg (directions_smul hy (zero_lt_one.trans_le hb))
    hs (directions_smul hv ht)).symm

theorem Far.spectral (h : Far J G) (hg : Regular J G)
    (hv : v ∈ Directions J) (ht : FullTrace G v T) : Supported J T :=
  support_of_halfspaces fun y hy => (h y hy).support_from_ray hg hy hv ht

end TensorWightman.QFT.Forward
