module

public import TensorWightman.InteriorPairing

@[expose] public section

/-!
# Tempered boundary values through the entire open cone

Uniform bounds on every bounded range of heights imply a common
linear error in the norm of the imaginary part. No angular separation
from the boundary of the cone is required when taking the limit.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory Metric
open scoped Real

namespace TensorWightman.QFT.Forward
open Profile Tube JointVacuum
open Scalar.TimeFirst (transport Test)

variable {n : ℕ} {J : Set (Fin n)} {I : Type} {F : I → ComplexPoints n → ℂ}
    {G : ComplexPoints n → ℂ} {y v : RealPoints n} {A : I → Functional n} {T : Functional n}

theorem HeightBounds.increment (h : HeightBounds J F) (ha : ∀ i, Regular J (F i))
    (f : Test n) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ y ∈ Directions J, ‖y‖ ≤ 1 →
      ∀ v ∈ Directions J, ‖v‖ ≤ 1 →
        dist (pairing (F i) f (v+y)) (pairing (F i) f y) ≤ C * ‖v‖ := by
  obtain ⟨C,hC,hb⟩ := h.rates ha (show (0:ℝ) ≤ 2 by norm_num) f
  refine ⟨C,hC,fun i y hy hny v hv hnv => ?_⟩
  let g := liftHeight (F i) y
  have hd (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :=
    (((ha i).lift hy).derivative hv f ht.1).hasDerivWithinAt (s := Ioc (0:ℝ) 1)
  have he (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      ‖evaluate g v (along v f) t * Complex.I‖ ≤ C * ‖v‖ := by
    rw [norm_mul,Complex.norm_I,mul_one]
    dsimp only [g]
    rw [evaluate_lift]
    apply hb _ _ (directions_add (directions_smul hv ht.1) hy)
    exact (norm_add_le _ _).trans ((add_le_add ((smul_norm_le ht.1 ht.2 _).trans hnv) hny).trans
      (by norm_num))
  have hl := (ha i).interior_limit f v hy
  have ht : Tendsto (fun s : ℝ => C * ‖v‖ * ‖1 - s‖) (𝓝[>] 0) (𝓝 (C * ‖v‖)) := by
    have h0 : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using! ((tendsto_const_nhds (x := (1:ℝ))).sub h0).norm.const_mul (C * ‖v‖)
  rw [dist_eq_norm]
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hl).norm ht
  filter_upwards [BoundaryPowers.small_heights] with s hs
  have h1 := (convex_Ioc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd he hs
    (right_mem_Ioc.mpr zero_lt_one)
  rwa [evaluate_lift (F i) f y v 1,one_smul] at h1

theorem HeightBounds.comparison (h : HeightBounds J F) (ha : ∀ i, Regular J (F i))
    (f : Test n) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ y ∈ Directions J, ‖y‖ ≤ 1 →
      ∀ v ∈ Directions J, ‖v‖ ≤ 1 →
        dist (pairing (F i) f y) (pairing (F i) f v) ≤ C * (‖y‖ + ‖v‖) := by
  obtain ⟨C,hC,hb⟩ := h.increment ha f
  refine ⟨C,hC,fun i y hy hny v hv hnv => ?_⟩
  apply (dist_triangle _ (pairing (F i) f (v+y)) _).trans
  rw [dist_comm (pairing (F i) f y),add_comm ‖y‖,mul_add]
  exact add_le_add (hb i y hy hny v hv hnv) (by rw [add_comm v y];exact hb i v hv hnv y hy hny)

/-- The trace is a limit through all directions, including arbitrarily
tangential approaches. -/
def BoundaryValue (J : Set (Fin n)) (G : ComplexPoints n → ℂ) (T : Functional n) : Prop :=
  ∀ f : Test n, Tendsto (pairing G f) (𝓝[Directions J] 0) (𝓝 (T (transport n f)))

lemma approach_zero (hy : y ∈ Directions J) :
    Tendsto (fun s : ℝ => s • y) (𝓝[>] 0) (𝓝[Directions J] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,eventually_mem_nhdsWithin.mono fun _ hs =>
    directions_smul hy hs⟩
  simpa [ContinuousWithinAt] using!
    (continuous_id.smul (continuous_const (y := y))).continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)

theorem BoundaryValue.ray (h : BoundaryValue J G T) (hy : y ∈ Directions J) : FullTrace G y T :=
  fun f => (h f).comp (approach_zero hy)

theorem BoundaryValue.unique {U : Functional n}
    (h : BoundaryValue J G T) (k : BoundaryValue J G U) : T = U := by
  obtain ⟨y,hy⟩ := directions_nonempty J
  exact (h.ray hy).unique (k.ray hy)

theorem HeightBounds.error (h : HeightBounds J F) (ha : ∀ i, Regular J (F i))
    (hv : v ∈ Directions J) (hw : ∀ i, FullTrace (F i) v (A i)) (f : Test n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ y ∈ Directions J, ‖y‖ ≤ 1 →
      dist (pairing (F i) f y) (A i (transport n f)) ≤ C * ‖y‖ := by
  obtain ⟨C,hC,hb⟩ := h.comparison ha f
  refine ⟨C,hC,fun i y hy hny => ?_⟩
  have h0 := (approach_zero hv).mono_right nhdsWithin_le_nhds
  have ht : Tendsto (fun s : ℝ => C * (‖y‖ + ‖s • v‖)) (𝓝[>] 0) (𝓝 (C * ‖y‖)) := by
    simpa using! ((tendsto_const_nhds (x := ‖y‖)).add h0.norm).const_mul C
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds.dist (hw i f)) ht
  filter_upwards [self_mem_nhdsWithin,h0.norm.eventually
    (ge_mem_nhds (by simp : ‖(0:RealPoints n)‖ < 1))] with s hs hsmall
  exact hb i y hy hny _ (directions_smul hv hs) hsmall

theorem HeightBounds.boundary (h : HeightBounds J F) (ha : ∀ i, Regular J (F i))
    (hv : v ∈ Directions J) (hw : ∀ i, FullTrace (F i) v (A i)) (i : I) :
    BoundaryValue J (F i) (A i) := by
  intro f
  obtain ⟨C,_,hc⟩ := h.error ha hv hw f
  have h0 : Tendsto (fun y : RealPoints n => C * ‖y‖) (𝓝[Directions J] 0) (𝓝 0) := by
    simpa [ContinuousWithinAt] using! (continuous_const.mul continuous_norm).continuousWithinAt
      (s := Directions J) (x := (0:RealPoints n)) (f := fun y => C * ‖y‖)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (closedBall_mem_nhds _ zero_lt_one)] with y hy hn
  rw [← dist_eq_norm]
  exact hc i y hy (by simpa [mem_closedBall] using! hn)

theorem HeightBound.tempered (h : HeightBound J G) (hd : DifferentiableOn ℂ G (domain J)) :
    ∃! T, BoundaryValue J G T := by
  obtain ⟨y,hy⟩ := directions_nonempty J
  have hb : HeightBounds J (fun _ : Unit => G) := h
  have ha := fun _ : Unit => h.regular hd
  obtain ⟨T,hw,_⟩ := (hb.ray hy).tempered ha hy ()
  have he := hb.boundary (A := fun _ => T) ha hy (fun _ => hw) ()
  exact ⟨T,he,fun _ k => k.unique he⟩

theorem Supported.full_boundary (h : Supported J T) : BoundaryValue J (kernel J T) T := by
  obtain ⟨y,hy⟩ := directions_nonempty J
  obtain ⟨C,N,hC,he⟩ := h.growth
  have hb : HeightBounds J (fun _ : Unit => kernel J T) := he.height hC
  exact hb.boundary (A := fun _ => T) (fun _ => h.extension.regular)
    hy (fun _ f => h.boundary f hy) ()

end TensorWightman.QFT.Forward
