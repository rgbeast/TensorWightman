module

public import TensorWightman.Poincare

@[expose] public section

/-!
# Continuous change of coordinates in Schwartz space

A compact tube controls each jet on a ball. One additional weight
controls the tail uniformly. This argument applies to continuously
varying invertible linear changes of variables in any finite dimension.
-/

noncomputable section
open Function Set Filter Topology Metric
open scoped Real InnerProductSpace

namespace TensorWightman.SchwartzIntegral

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : Type} [TopologicalSpace A]

/-- Local seminorm bounds and joint continuity of jets suffice for
continuity with values in Schwartz space. -/
theorem continuous_of_jet_bound [ProperSpace X] (F : A → SchwartzMap X ℂ)
    (hj : ∀ j, Continuous (fun p : A × X => jet j p.2 (F p.1)))
    (hb : ∀ k j, ∃ b : A → ℝ, Continuous b ∧ ∀ a, sn k j (F a) ≤ b a) :
    Continuous F := by
  refine continuous_iff_continuousAt.mpr (fun a => ?_)
  apply ((schwartz_withSeminorms ℂ X ℂ).tendsto_nhds _ _).mpr
  rintro ⟨k,j⟩ ε hε
  obtain ⟨b,hb,hs⟩ := hb (k+1) j
  have hp : 0 ≤ b a := (apply_nonneg _ _).trans (hs a)
  let c := b a + 1 + b a
  have hc : 0 < c := by dsimp only [c]; positivity
  let r := c / (ε/2)
  let D (p : A × X) := ‖p.2‖^k * ‖jet j p.2 (F p.1 - F a)‖
  have hd : Continuous D := by
    simp only [D,map_sub]
    exact (continuous_snd.norm.pow k).mul ((hj j).sub
      ((hj j).comp (continuous_const.prodMk continuous_snd))).norm
  have hu : {a} ×ˢ closedBall (0 : X) r ⊆ {p | D p < ε/2} := by
    rintro ⟨y,x⟩ ⟨h,_⟩
    have e : y = a := h
    simpa only [D,e,sub_self,map_zero,norm_zero,mul_zero,mem_ofPred_eq] using! half_pos hε
  obtain ⟨U,V,hU,_,ha,hV,ht⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall _ _) (isOpen_lt hd continuous_const) hu
  filter_upwards [hU.mem_nhds (ha (mem_singleton a)),
    hb.continuousAt.eventually (gt_mem_nhds (show b a < b a + 1 by linarith))] with y hy hby
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply SchwartzMap.seminorm_le_bound ℂ k j _ (half_pos hε).le
  intro x
  by_cases hx : x ∈ closedBall (0 : X) r
  · exact (show D (y,x) < ε/2 from ht ⟨hy,hV hx⟩).le
  rw [mem_closedBall,dist_zero_right,not_le] at hx
  have he : sn (k+1) j (F y - F a) ≤ c := by
    refine (map_sub_le_add _ _ _).trans (add_le_add ((hs y).trans ?_) (hs a))
    exact le_of_lt hby
  have hpos : 0 < ‖x‖ := lt_trans (div_pos hc (half_pos hε)) hx
  apply le_of_mul_le_mul_left _ hpos
  rw [← mul_assoc,← pow_succ']
  exact (SchwartzMap.le_seminorm ℂ (k+1) j (F y - F a) x).trans
    (he.trans (div_le_iff₀ (half_pos hε) |>.mp hx.le))

lemma pullback_seminorm (e : X ≃L[ℝ] X) (f : SchwartzMap X ℂ) (k j : ℕ) :
    sn k j (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e f) ≤
      ‖e.symm.toContinuousLinearMap‖^k * sn k j f * ‖e.toContinuousLinearMap‖^j := by
  apply SchwartzMap.seminorm_le_bound ℂ k j _ (by positivity)
  intro x
  let T := e.toContinuousLinearMap
  have hx : ‖x‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖T x‖ := by
    simpa only [T,ContinuousLinearEquiv.coe_coe,e.symm_apply_apply] using!
      e.symm.toContinuousLinearMap.le_opNorm (e x)
  change ‖x‖^k * ‖iteratedFDeriv ℝ j (f ∘ T) x‖ ≤ _
  rw [T.iteratedFDeriv_comp_right (f := ⇑f) f.smooth' x (by simp)]
  apply (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx k)
    (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) (norm_nonneg _)
      (by positivity)).trans
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow,← mul_assoc,
    mul_assoc _ (‖T x‖^k)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (SchwartzMap.le_seminorm ℂ k j f (T x)) (by positivity)) (by positivity)

theorem continuous_pullback [ProperSpace X] (e : A → X ≃L[ℝ] X)
    (he : Continuous (fun a => (e a).toContinuousLinearMap))
    (hi : Continuous (fun a => (e a).symm.toContinuousLinearMap))
    (f : SchwartzMap X ℂ) :
    Continuous (fun a => SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (e a) f) := by
  apply continuous_of_jet_bound
  · intro j
    let T (p : A × X) := (e p.1).toContinuousLinearMap
    have ht : Continuous T := he.comp continuous_fst
    let C := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
      ℝ (fun _ : Fin j => X) (fun _ : Fin j => X) ℂ
    have hc := C.cont.comp (continuous_pi (fun _ => ht))
    have hf : Continuous (fun p : A × X => iteratedFDeriv ℝ j f (T p p.2)) :=
      (f.smooth'.continuous_iteratedFDeriv (mod_cast le_top)).comp
      (ht.clm_apply continuous_snd)
    refine (hc.clm_apply hf).congr (fun p => ?_)
    change _ = iteratedFDeriv ℝ j (f ∘ T p) p.2
    rw [(T p).iteratedFDeriv_comp_right (f := ⇑f) f.smooth' p.2 (by simp)]
    rfl
  · intro k j
    exact ⟨_,((hi.norm.pow k).mul continuous_const).mul (he.norm.pow j),
      fun a => pullback_seminorm (e a) f k j⟩

end TensorWightman.SchwartzIntegral
