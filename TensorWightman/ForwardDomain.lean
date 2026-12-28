module

public import TensorWightman.ForwardWick

@[expose] public section

/-!
# Convexity of the tubes and identification from an interior germ

A common holomorphic function with the stated distributional boundary
identifies the two distributions. This is the direction from an interior
germ to boundary data and needs no polynomial bound.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace RealInnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.Forward
open Profile Tube JointVacuum
open Scalar.TimeFirst (front transport)

variable {n : ℕ} {J : Set (Fin n)} {T U : Functional n}

lemma step_add (x y : RealPoints n) (i : Fin n) :
    step (x+y) i = step x i + step y i := by
  by_cases h : i.val = 0
  · simp [step,h]
  simp only [step,h,Pi.add_apply]
  exact add_sub_add_comm _ _ _ _

lemma step_smul (t : ℝ) (y : RealPoints n) (i : Fin n) :
    step (t • y) i = t • step y i := by
  by_cases h : i.val = 0 <;> simp [step,h,smul_sub]

lemma margin_smul {t : ℝ} (ht : 0 ≤ t) (y : RealPoints n) (i : Fin n) :
    margin (t • y) i = t * margin y i := by
  change step _ i 0 - ‖Cluster.spaceMap (front.symm (step _ i))‖ =
    t * (step _ i 0 - ‖Cluster.spaceMap (front.symm (step _ i))‖)
  rw [step_smul,_root_.map_smul,_root_.map_smul,norm_smul,Real.norm_of_nonneg ht,mul_sub]
  rfl

lemma margin_add (x y : RealPoints n) (i : Fin n) :
    margin x i + margin y i ≤ margin (x+y) i := by
  let f := Cluster.spaceMap.comp front.symm.toContinuousLinearMap
  change step _ i 0 - ‖f (step _ i)‖ + (step _ i 0 - ‖f (step _ i)‖) ≤
    step _ i 0 - ‖f (step _ i)‖
  rw [step_add,map_add,Pi.add_apply]
  linarith [norm_add_le (f (step x i)) (f (step y i))]

theorem directions_smul {y : RealPoints n} (hy : y ∈ Directions J) {t : ℝ} (ht : 0 < t) :
    t • y ∈ Directions J := by
  intro i hi
  rw [margin_smul ht.le]
  exact mul_pos ht (hy i hi)

theorem directions_convex (J : Set (Fin n)) : Convex ℝ (Directions J) := by
  intro x hx y hy a b ha hb e i hi
  apply lt_of_lt_of_le _ (margin_add _ _ _)
  rw [margin_smul ha,margin_smul hb]
  rcases ha.eq_or_lt with he|hl
  · subst a
    rw [zero_add] at e
    simpa [e] using! hy i hi
  exact add_pos_of_pos_of_nonneg (mul_pos hl (hx i hi)) (mul_nonneg hb (hy i hi).le)

theorem domain_convex (J : Set (Fin n)) : Convex ℝ (domain J) := by
  intro x hx y hy a b ha hb e
  have him : imagPart (a • x + b • y) = a • imagPart x + b • imagPart y := by
    funext i j
    simp [imagPart]
  change imagPart _ ∈ Directions _
  rw [him]
  exact directions_convex J hx hy ha hb e

lemma directions_nonempty (J : Set (Fin n)) : (Directions J).Nonempty := by
  obtain ⟨x,hx⟩ := chamber_nonempty n
  exact ⟨imagPart (wick x),wick_domain hx J⟩

lemma point_mem (x : RealPoints n) {y : RealPoints n} (hy : y ∈ Directions J) :
    point x y ∈ domain J := by
  change imagPart _ ∈ Directions _
  rwa [imag_point]

theorem Extension.boundary_unique {G H : ComplexPoints n → ℂ} (h : Extension J T G)
    (k : Extension J U H) (e : EqOn G H (domain J)) : T = U := by
  obtain ⟨y,hy⟩ := directions_nonempty J
  apply ContinuousLinearMap.ext
  intro f
  obtain ⟨g,rfl⟩ := (transport n).surjective f
  refine tendsto_nhds_unique ((h.boundary g y hy).congr' ?_) (k.boundary g y hy)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact integral_congr_ae (ae_of_all _ fun x =>
    congrArg (fun z => z * g x) (e (point_mem x (directions_smul hy ht))))

theorem line_identity {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {s : Set X}
    (ho : IsOpen s) (cv : Convex ℝ s) {G H : X → ℂ} (h : DifferentiableOn ℂ G s)
    (k : DifferentiableOn ℂ H s) {z : X} (hz : z ∈ s)
    (he : G =ᶠ[𝓝 z] H) : EqOn G H s := by
  intro w hw
  let R := (ContinuousLinearMap.id ℂ ℂ).smulRight (w-z)
  let p : ℂ → X := fun a => z + R a
  have dp : Differentiable ℂ p := (differentiable_const z).add R.differentiable
  have op := ho.preimage dp.continuous
  have cp : Convex ℝ (p ⁻¹' s) :=
    (cv.translate_preimage_right z).linear_preimage
      (R.restrictScalars ℝ).toLinearMap
  have p0 : p 0 = z := by simp [p]
  have p1 : p 1 = w := by simp [p,R]
  have a := (h.comp dp.differentiableOn (mapsTo_preimage p _)).analyticOnNhd op
  have b := (k.comp dp.differentiableOn (mapsTo_preimage p _)).analyticOnNhd op
  have hp : Tendsto p (𝓝 0) (𝓝 z) := by simpa only [p0] using! dp.continuous.tendsto 0
  have h0 : (0 : ℂ) ∈ p ⁻¹' s := show p 0 ∈ s by rwa [p0]
  have h1 : (1 : ℂ) ∈ p ⁻¹' s := show p 1 ∈ s by rwa [p1]
  have e := a.eqOn_of_preconnected_of_eventuallyEq b cp.isPreconnected
    h0 (he.comp_tendsto hp) h1
  simpa only [Function.comp_apply,p1] using! e

theorem Extension.germ_unique {G H : ComplexPoints n → ℂ} (h : Extension J T G)
    (k : Extension J U H) {z : ComplexPoints n} (hz : z ∈ domain J)
    (he : G =ᶠ[𝓝 z] H) : T = U := by
  exact h.boundary_unique k (line_identity (domain_open J) (domain_convex J)
    h.holomorphic k.holomorphic hz he)

end TensorWightman.QFT.Forward
