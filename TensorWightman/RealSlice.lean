module

public import TensorWightman.ForwardUniqueness

@[expose] public section

/-!
# A uniqueness set in a convex complex domain

The real image need only span the complex space. Equality in a real
neighborhood propagates along two successive families of complex lines.
No norm control on the functions near the boundary is involved.
-/

noncomputable section
open Function Filter Set Topology

namespace TensorWightman.QFT.Forward
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {s : Set X} {G H : X → ℂ}

lemma real_germ_accumulates {f g : ℂ → ℂ}
    (h : ∀ᶠ t : ℝ in 𝓝 0, f t = g t) :
    ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = g z := by
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝[≠] (0:ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,?_⟩
    · simpa using! Complex.continuous_ofReal.continuousWithinAt (x := (0:ℝ)) (s := Ioi 0)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  intro hn
  obtain ⟨t,he,hne⟩ := ((h.filter_mono nhdsWithin_le_nhds).and (ht.eventually hn)).exists
  exact hne he

lemma line_of_real_germ (ho : IsOpen s) (cv : Convex ℝ s)
    (h : DifferentiableOn ℂ G s) (k : DifferentiableOn ℂ H s)
    {x v : X} (hx : x ∈ s) {w : ℂ} (hw : x + w • v ∈ s)
    (he : ∀ᶠ t : ℝ in 𝓝 0, G (x + (t:ℂ) • v) = H (x + (t:ℂ) • v)) :
    G (x + w • v) = H (x + w • v) := by
  let R := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  let p : ℂ → X := fun t => x + R t
  have dp : Differentiable ℂ p := (differentiable_const _).add R.differentiable
  have op := ho.preimage dp.continuous
  have cp : Convex ℝ (p ⁻¹' s) :=
    (cv.translate_preimage_right x).linear_preimage (R.restrictScalars ℝ).toLinearMap
  have hp0 : p 0 ∈ s := by simpa [p] using! hx
  have a := (h.comp dp.differentiableOn (mapsTo_preimage p _)).analyticOnNhd op
  have b := (k.comp dp.differentiableOn (mapsTo_preimage p _)).analyticOnNhd op
  exact a.eqOn_of_preconnected_of_frequently_eq b cp.isPreconnected
    (show (0:ℂ) ∈ p ⁻¹' s from hp0) (real_germ_accumulates (f := G ∘ p) (g := H ∘ p) he)
    (show w ∈ p ⁻¹' s from hw)

theorem real_form_unique (ho : IsOpen s) (cv : Convex ℝ s)
    (h : DifferentiableOn ℂ G s) (k : DifferentiableOn ℂ H s)
    (L : Y →ₗ[ℝ] X) (hl : ∀ z : X, ∃ a b, L a + Complex.I • L b = z)
    {x : Y} (hx : L x ∈ s) (he : G ∘ L =ᶠ[𝓝 x] H ∘ L) : EqOn G H s := by
  intro z hz
  obtain ⟨a,b,hab⟩ := hl (z - L x)
  have hp : L x + (1:ℂ) • (z - L x) = z := by rw [one_smul,add_comm,sub_add_cancel]
  rw [← hp]
  refine line_of_real_germ ho cv h k hx (by rwa [hp]) ?_
  have ht (v : X) : ∀ᶠ t : ℝ in 𝓝 0, L x + (t:ℂ) • v ∈ s := by
    have hc := (continuous_const.add (Complex.continuous_ofReal.smul continuous_const) :
      Continuous (fun t : ℝ => L x + (t:ℂ) • v))
    exact hc.continuousAt.eventually (ho.eventually_mem (by simpa using! hx))
  have hu (u v : Y) : Tendsto (fun t : ℝ => u + t • v) (𝓝 0) (𝓝 u) := by
    simpa using! (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous (fun t : ℝ => u + t • v)).tendsto 0
  filter_upwards [ht (L a),ht (z-L x),(hu x a).eventually (eventually_eventually_nhds.mpr he)]
    with t h₁ h₂ h₃
  have hs : L (x + t • a) + Complex.I • ((t:ℂ) • L b) = L x + (t:ℂ) • (z-L x) := by
    rw [map_add,map_smul,← Complex.coe_smul,← hab,smul_add,smul_comm Complex.I,add_assoc]
  rw [← hs]
  have h₀ : L (x + t • a) ∈ s := by rwa [map_add,map_smul,← Complex.coe_smul]
  refine line_of_real_germ ho cv h k h₀ (by rwa [hs]) ?_
  filter_upwards [(hu (x + t • a) (t • b)).eventually h₃] with u hu'
  simpa only [comp_apply,map_add,map_smul,Complex.coe_smul] using! hu'

end TensorWightman.QFT.Forward
