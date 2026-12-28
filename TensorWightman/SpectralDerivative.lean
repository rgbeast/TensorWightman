module

public import TensorWightman.SpectralLimits

@[expose] public section

/-!
# Differentiation in the simultaneous spectral representation

For a line of operators whose scalar derivatives are largest at zero,
strong differentiation on a convex interval is equivalent to the
pointwise derivative formula. The slope estimate is uniform in the
time parameter and may depend on the spectral variable.
-/

noncomputable section
open MeasureTheory Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate ENNReal

namespace TensorWightman.QFT.PVM.Family

lemma bound_slope {S : Set ℝ} (hs : Convex ℝ S) (h0 : (0 : ℝ) ∈ S)
    {f g : ℝ → ℂ} (hd : ∀ t ∈ S, HasDerivWithinAt f (g t) S t)
    (hb : ∀ t ∈ S, ‖g t‖ ≤ ‖g 0‖) {t : ℝ} (ht : t ∈ S \ {0}) :
    ‖slope f 0 t - g 0‖ ^ 2 ≤ 4 * ‖g 0‖ ^ 2 := by
  have ht' : t ≠ 0 := ht.2
  have he := hs.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb h0 ht.1
  have hn : ‖slope f 0 t‖ ≤ ‖g 0‖ := by
    rw [slope_def_module,norm_smul,norm_inv,inv_mul_le_iff₀
      (norm_pos_iff.mpr (sub_ne_zero.mpr ht')),mul_comm]
    exact he
  have hle := (norm_sub_le (slope f 0 t) (g 0)).trans (add_le_add_left hn _)
  rw [← two_mul] at hle
  convert pow_le_pow_left₀ (norm_nonneg _) hle 2 using 1
  ring

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {P : PVM E} (F : Family P)

theorem differentiate {S : Set ℝ} (hs : Convex ℝ S) (h0 : (0 : ℝ) ∈ S)
    [(𝓝[S \ {0}] (0 : ℝ)).NeBot]
    {a : ℝ → E} {f g : F.X → ℝ → ℂ}
    (he : ∀ t, ∀ᵐ z ∂F.measure, F.ψ (a t) z = f z t)
    (hd : ∀ᵐ z ∂F.measure, ∀ t ∈ S, HasDerivWithinAt (f z) (g z t) S t)
    (hb : ∀ᵐ z ∂F.measure, ∀ t ∈ S, ‖g z t‖ ≤ ‖g z 0‖) (y : E) :
    HasDerivWithinAt a y S 0 ↔ ∀ᵐ z ∂F.measure, F.ψ y z = g z 0 := by
  have ha (t : ℝ) : ∀ᵐ z ∂F.measure, F.ψ (slope a 0 t) z = slope (f z) 0 t := by
    filter_upwards [F.psi_slope a t,he t,he 0] with z hz h1 h2
    rw [hz,h1,h2,slope_def_module,sub_zero]
  have ht : ∀ᵐ z ∂F.measure, Tendsto (fun t => slope (f z) 0 t)
      (𝓝[S \ {0}] (0 : ℝ)) (𝓝 (g z 0)) :=
    hd.mono fun _ h => hasDerivWithinAt_iff_tendsto_slope.mp (h 0 h0)
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine ⟨fun h => @pointwise E _ _ _ P F ℝ _ _ (slope a 0)
    (fun t z => slope (f z) 0 t) y _ (fun z => g z 0) h ha ht,fun h => ?_⟩
  refine @strong E _ _ _ P F ℝ (𝓝[S \ {0}] (0 : ℝ)) _ (slope a 0)
    (fun t z => slope (f z) 0 t) y (fun z => 4 * ‖F.ψ y z‖^2)
    (Eventually.of_forall ha) ?_ ((F.square y).const_mul 4) ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht'
    filter_upwards [h,hd,hb] with z hz hd' hb'
    rw [hz]
    exact bound_slope hs h0 hd' hb' ht'
  · filter_upwards [h,ht] with z hz ht'
    rwa [hz]

end TensorWightman.QFT.PVM.Family
