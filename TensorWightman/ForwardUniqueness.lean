module

public import TensorWightman.ForwardSmear
public import TensorWightman.CompactSeparation

@[expose] public section

/-!
# Uniqueness from a distributional limit along one interior direction

One may test only on compactly supported smooth functions. Neither
polynomial growth nor a spectrum hypothesis is needed for uniqueness.
The conclusion concerns the open tube and makes no assertion about
the representatives outside it.
-/

noncomputable section
open Set Function Filter Topology Metric MeasureTheory
open scoped Real

namespace TensorWightman.QFT.Forward
open Profile Tube JointVacuum
open Scalar.TimeFirst (transport Test)

variable {n : ℕ} {J : Set (Fin n)} {G H : ComplexPoints n → ℂ}
    {T : Functional n} {y : RealPoints n}

theorem ZeroTrace.slice (h : ZeroTrace G y) (hd : DifferentiableOn ℂ G (domain J))
    (hy : y ∈ Directions J) (x : RealPoints n) : G (point x y) = 0 := by
  apply zero_of_compact_pairings (μ := volume) (slice_continuous hd.continuousOn hy) _ x
  intro f hf
  have hi : Complex.I ∈ Reeh.upper := by simp [Reeh.upper]
  have he := Reeh.zero_of_upper_limit (smearRay_holomorphic hd hy hf)
    (h.smear_limit hd.continuousOn hy hf) hi
  simpa only [smearRay,ray_eq,Complex.I_re,Complex.I_im,zero_smul,add_zero,one_smul] using! he

lemma add_point (a b x y : RealPoints n) : point a b + point x y = point (a+x) (b+y) := by
  funext i j
  simp [point,add_mul]
  ring

lemma real_accumulation {f : ℂ → ℂ} (h : ∀ t : ℝ, f t = 0) :
    ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = 0 := by
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝[≠] (0:ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,?_⟩
    · simpa using! Complex.continuous_ofReal.continuousWithinAt (x := (0:ℝ)) (s := Ioi 0)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  intro hn
  obtain ⟨t,he⟩ := (ht.eventually hn).exists
  exact he (h t)

lemma real_line_zero {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {s : Set X}
    (ho : IsOpen s) (cv : Convex ℝ s) {F : X → ℂ} (hd : DifferentiableOn ℂ F s)
    {x v : X} (hx : x ∈ s) (hi : x + Complex.I • v ∈ s)
    (he : ∀ t : ℝ, F (x + (t:ℂ) • v) = 0) : F (x + Complex.I • v) = 0 := by
  let R := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  let p : ℂ → X := fun t => x + R t
  have dp : Differentiable ℂ p := (differentiable_const _).add R.differentiable
  have op := ho.preimage dp.continuous
  have cp : Convex ℝ (p ⁻¹' s) :=
    (cv.translate_preimage_right x).linear_preimage (R.restrictScalars ℝ).toLinearMap
  have hp0 : p 0 ∈ s := by simpa [p] using! hx
  have a := (hd.comp dp.differentiableOn (mapsTo_preimage p _)).analyticOnNhd op
  have b : AnalyticOnNhd ℂ (fun _ : ℂ => (0:ℂ)) (p ⁻¹' s) :=
    fun _ _ => analyticAt_const
  exact a.eqOn_of_preconnected_of_frequently_eq b cp.isPreconnected
    (show (0:ℂ) ∈ p ⁻¹' s from hp0) (real_accumulation (f := F ∘ p) he)
    (show Complex.I ∈ p ⁻¹' s from hi)

lemma shifted_ray (x y v : RealPoints n) (t : ℂ) :
    point x y + t • point v 0 = point (x + t.re • v) (y + t.im • v) := by
  have e : t • point v 0 = ray 0 v t := by
    unfold ray
    rw [show point (0:RealPoints n) 0 = 0 by ext; simp [point],zero_add]
  rw [e,ray_eq,zero_add,add_point]

/-- Analytic continuation along a complex line transverse to the slice. -/
theorem zero_of_slice (hd : DifferentiableOn ℂ G (domain J)) (hy : y ∈ Directions J)
    (he : ∀ x, G (point x y) = 0) : EqOn G 0 (domain J) := by
  intro z hz
  let v := imagPart z - y
  have hpi : point (realPart z) y + Complex.I • point v 0 = z := by
    rw [shifted_ray,Complex.I_re,Complex.I_im,zero_smul,one_smul,add_zero]
    have e : y + v = imagPart z := by rw [add_comm];exact sub_add_cancel _ _
    rw [e,point_parts]
  change G z = 0
  rw [← hpi]
  apply real_line_zero (domain_open J) (domain_convex J) hd (point_mem _ hy) (by rwa [hpi])
  intro t
  rw [shifted_ray,Complex.ofReal_im,zero_smul,add_zero]
  exact he _

theorem ZeroTrace.unique (h : ZeroTrace G y) (hd : DifferentiableOn ℂ G (domain J))
    (hy : y ∈ Directions J) : EqOn G 0 (domain J) :=
  zero_of_slice hd hy (h.slice hd hy)

def WeakTrace (G : ComplexPoints n → ℂ) (y : RealPoints n) (u : Test n → ℂ) : Prop :=
  ∀ f : Test n, HasCompactSupport ⇑f →
    Tendsto (fun t : ℝ => ∫ x, G (point x (t • y)) * f x)
      (𝓝[>] 0) (𝓝 (u f))

theorem WeakTrace.unique {u : Test n → ℂ} (h : WeakTrace G y u) (k : WeakTrace H y u)
    (hy : y ∈ Directions J)
    (hg : DifferentiableOn ℂ G (domain J)) (hh : DifferentiableOn ℂ H (domain J)) :
    EqOn G H (domain J) := by
  have hz : ZeroTrace (fun z => G z - H z) y := by
    intro f hf
    have ht := (h f hf).sub (k f hf)
    rw [sub_self] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hs := directions_smul hy ht
    have hi := ((slice_continuous hg.continuousOn hs).mul f.continuous).integrable_of_hasCompactSupport
      (μ := volume) (hf.mul_left (f := fun x => G (point x (t • y))))
    have hj := ((slice_continuous hh.continuousOn hs).mul f.continuous).integrable_of_hasCompactSupport
      (μ := volume) (hf.mul_left (f := fun x => H (point x (t • y))))
    simp only [sub_mul]
    exact (integral_sub hi hj).symm
  exact fun z he => sub_eq_zero.mp (hz.unique (hg.sub hh) hy he)

def Trace (G : ComplexPoints n → ℂ) (y : RealPoints n) (T : Functional n) : Prop :=
  WeakTrace G y (fun f => T (transport n f))

theorem Trace.unique (h : Trace G y T) (k : Trace H y T) (hy : y ∈ Directions J)
    (hg : DifferentiableOn ℂ G (domain J)) (hh : DifferentiableOn ℂ H (domain J)) :
    EqOn G H (domain J) :=
  WeakTrace.unique h k hy hg hh

theorem Extension.trace (h : Extension J T G) (hy : y ∈ Directions J) : Trace G y T :=
  fun f _ => h.boundary f y hy

theorem Extension.unique (h : Extension J T G) (k : Extension J T H) :
    EqOn G H (domain J) := by
  obtain ⟨y,hy⟩ := directions_nonempty J
  exact (h.trace hy).unique (k.trace hy) hy h.holomorphic k.holomorphic

theorem Supported.identify (h : Supported J T) (hg : DifferentiableOn ℂ G (domain J))
    (hy : y ∈ Directions J) (ht : Trace G y T) : EqOn G (kernel J T) (domain J) :=
  ht.unique (h.extension.trace hy) hy hg h.extension.holomorphic

end TensorWightman.QFT.Forward
