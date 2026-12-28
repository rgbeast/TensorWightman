module

public import TensorWightman.ForwardDomain
public import TensorWightman.HolomorphicSmearing
public import TensorWightman.MovingCompact
public import TensorWightman.UpperUniqueness

@[expose] public section

/-!
# Smearing on the real part of a complex line

Pointwise weak convergence on compactly supported tests along a single
ray controls translated tests at every finite real point of that line.
-/

noncomputable section
open Set Function Filter Topology Metric MeasureTheory
open scoped Real Pointwise

namespace TensorWightman.QFT.Forward
open Profile Tube JointVacuum
open Scalar.TimeFirst (chart transport Test)

variable {n : ℕ} {J : Set (Fin n)} {G : ComplexPoints n → ℂ} {y : RealPoints n}

def ZeroTrace (G : ComplexPoints n → ℂ) (y : RealPoints n) : Prop :=
  ∀ f : Test n, HasCompactSupport ⇑f →
    Tendsto (fun t : ℝ => ∫ x, G (point x (t • y)) * f x) (𝓝[>] 0) (𝓝 0)

def ray (x y : RealPoints n) (w : ℂ) : ComplexPoints n :=
  point x 0 + w • point y 0

lemma ray_eq (x y : RealPoints n) (w : ℂ) :
    ray x y w = point (x + w.re • y) (w.im • y) := by
  funext i j
  simp [ray,point]
  conv_lhs => rw [← Complex.re_add_im w]
  ring

lemma point_continuous (n : ℕ) : Continuous (uncurry (@point n)) := by
  unfold uncurry point
  fun_prop

lemma ray_continuous (y : RealPoints n) :
    Continuous (fun p : ℂ × RealPoints n => ray p.2 y p.1) := by
  unfold ray point
  fun_prop

lemma ray_differentiable (x y : RealPoints n) : Differentiable ℂ (ray x y) :=
  (differentiable_const _).add (differentiable_id.smul_const _)

lemma ray_mem (x : RealPoints n) (hy : y ∈ Directions J) {z : ℂ} (hz : z ∈ Reeh.upper) :
    ray x y z ∈ domain J := by
  rw [ray_eq]
  exact point_mem _ (directions_smul hy hz)

lemma slice_continuous (hc : ContinuousOn G (domain J)) (hy : y ∈ Directions J) :
    Continuous (fun x => G (point x y)) :=
  hc.comp_continuous ((point_continuous _).comp
    (continuous_id.prodMk continuous_const)) fun x => point_mem x hy

def smearRay (G : ComplexPoints n → ℂ) (y : RealPoints n) (f : Test n) (z : ℂ) :=
  ∫ x, G (ray x y z) * f x

theorem smearRay_holomorphic (hd : DifferentiableOn ℂ G (domain J)) (hy : y ∈ Directions J)
    {f : Test n} (hc : HasCompactSupport ⇑f) : DifferentiableOn ℂ (smearRay G y f) Reeh.upper :=
  holomorphic_smearing volume (F := fun w x => G (ray x y w)) Reeh.open_upper
    (hd.continuousOn.comp (ray_continuous y).continuousOn fun _ h => ray_mem _ hy h.1)
    (fun x => hd.comp (ray_differentiable x y).differentiableOn fun _ h => ray_mem x hy h)
    f.continuous hc

theorem translate_time_first (f : Test n) : Continuous (fun a => translateTest a f) := by
  have h := (transport n).symm.continuous.comp
    ((translate_continuous (transport n f)).comp (chart n).symm.continuous)
  apply h.congr
  intro a
  apply SchwartzMap.ext
  intro x
  change f (chart n ((chart n).symm x - (chart n).symm a)) = f (x-a)
  rw [map_sub,(chart n).apply_symm_apply,(chart n).apply_symm_apply]

lemma smearRay_translate (G : ComplexPoints n → ℂ) (y : RealPoints n) (f : Test n) (z : ℂ) :
    smearRay G y f z =
      ∫ x, G (point x (z.im • y)) * translateTest (z.re • y) f x := by
  rw [smearRay,← integral_add_right_eq_self
    (fun x => G (point x (z.im • y)) * translateTest (z.re • y) f x) (z.re • y)]
  apply integral_congr_ae
  filter_upwards with x
  rw [ray_eq,translateTest_apply,add_sub_cancel_right]

theorem ZeroTrace.smear_limit (h : ZeroTrace G y) (hg : ContinuousOn G (domain J))
    (hy : y ∈ Directions J) {f : Test n} (hc : HasCompactSupport ⇑f) (t : ℝ) :
    Tendsto (smearRay G y f) (𝓝[Reeh.upper] (t:ℂ)) (𝓝 0) := by
  have hi : Tendsto Complex.im (𝓝[Reeh.upper] (t:ℂ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,self_mem_nhdsWithin⟩
    exact Complex.continuous_im.continuousWithinAt
  have hr : Tendsto (fun z : ℂ => z.re • y) (𝓝[Reeh.upper] (t:ℂ)) (𝓝 (t • y)) :=
    (Complex.continuous_re.smul continuous_const).continuousWithinAt
  let K := closedBall (t • y) 1
  let A (z : ℂ) (x : RealPoints n) := G (point x (z.im • y))
  let v (z : ℂ) := translateTest (z.re • y) f
  have ha : ∀ᶠ z in 𝓝[Reeh.upper] (t:ℂ), Continuous (A z) :=
    (eventually_mem_nhdsWithin).mono fun _ hz => slice_continuous hg (directions_smul hy hz)
  have hs : IsCompact (tsupport ⇑f) := hc
  have he : ∀ᶠ z in 𝓝[Reeh.upper] (t:ℂ), support ⇑(v z) ⊆ tsupport ⇑f + K := by
    filter_upwards [hr.eventually (closedBall_mem_nhds _ zero_lt_one)] with z hz
    intro x hx
    exact ⟨x-z.re • y,subset_tsupport _ hx,z.re • y,hz,sub_add_cancel _ _⟩
  have hv : Tendsto v (𝓝[Reeh.upper] (t:ℂ)) (𝓝 (translateTest (t • y) f)) :=
    ((translate_time_first f).tendsto _).comp hr
  have hw := Schwartz.compact_moving_zero (μ := volume) ha
    (fun g hgc => (h g hgc).comp hi) hv (hs.add (isCompact_closedBall _ _)) he
  exact hw.congr' (Eventually.of_forall fun z => (smearRay_translate _ _ _ z).symm)

end TensorWightman.QFT.Forward
