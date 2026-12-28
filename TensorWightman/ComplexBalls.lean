module

public import TensorWightman.Foundation

@[expose] public section

/-!
# Cauchy estimates on a complex normed space

Restricting to lines gives an operator-norm estimate for the full
Fréchet derivative. A uniform limit on compact sets therefore has
locally uniformly convergent derivatives in finite dimension.
-/

noncomputable section
open Set Filter Topology Metric Function
open scoped Real

namespace TensorWightman.QFT.NormalFamily

variable {X I : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {s : Set X} {f g : X → ℂ} {x : X} {R C : ℝ} {F : I → X → ℂ} {L : Filter I}

lemma derivative_bound (ho : IsOpen s) (hd : DifferentiableOn ℂ f s)
    (hr : 0 < R) (hs : closedBall x R ⊆ s)
    (hb : ∀ z ∈ closedBall x R, ‖f z‖ ≤ C) : ‖fderiv ℂ f x‖ ≤ C / R := by
  have hx := closedBall_mem_nhds x hr
  have hc := (norm_nonneg _).trans (hb x (mem_of_mem_nhds hx))
  rw [← ContinuousLinearMap.norm_restrictScalars (𝕜' := ℝ)]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg hc hr.le)
  intro v hv
  let p : ℂ → X := fun w => w • v + x
  have hp (w : ℂ) : HasDerivAt p v w := by
    simpa [p] using (((hasDerivAt_id w).smul_const v).add_const x)
  have hm : MapsTo p (closedBall (0:ℂ) R) (closedBall x R) := by
    intro w hw
    simpa [mem_closedBall,p,dist_eq_norm,norm_smul,hv] using mem_closedBall.mp hw
  have h₁ : DiffContOnCl ℂ (f ∘ p) (ball (0:ℂ) R) := by
    apply DifferentiableOn.diffContOnCl
    exact hd.comp (fun w _ => (hp w).differentiableAt.differentiableWithinAt)
      (fun _ hw => hs (hm (closure_ball_subset_closedBall hw)))
  have h₂ := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr h₁
    (fun w hw => hb _ (hm (sphere_subset_closedBall hw)))
  have h₃ : HasFDerivAt f (fderiv ℂ f x) (p 0) := by
    simpa [p] using (hd.differentiableAt (ho.mem_nhds (hs (mem_of_mem_nhds hx)))).hasFDerivAt
  rw [(h₃.comp_hasDerivAt 0 (hp 0)).deriv] at h₂
  exact h₂

omit [NormedSpace ℂ X] in
lemma smaller_ball {y : X} (hy : y ∈ ball x (R/2)) :
    closedBall y (R/2) ⊆ closedBall x R :=
  closedBall_subset_closedBall' (by linarith [mem_ball.mp hy])

lemma distance_bound (ho : IsOpen s) (hd : DifferentiableOn ℂ f s)
    (hr : 0 < R) (hs : closedBall x R ⊆ s)
    (hb : ∀ z ∈ closedBall x R, ‖f z‖ ≤ C) {y : X} (hy : y ∈ ball x (R/2)) :
    dist (f y) (f x) ≤ (C / (R/2)) * dist y x := by
  have he (z : X) (hz : z ∈ ball x (R/2)) : closedBall z (R/2) ⊆ s :=
    (smaller_ball hz).trans hs
  rw [dist_eq_norm,dist_eq_norm]
  refine (convex_ball x (R/2)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ)
    (fun z hz => hd.differentiableAt (mem_of_superset (closedBall_mem_nhds z
      (half_pos hr)) (he z hz))) (fun z hz => derivative_bound ho hd (half_pos hr) (he z hz)
        (fun _ hw => hb _ (smaller_ball hz hw))) (mem_ball_self (half_pos hr)) hy

lemma derivative_cauchy (ho : IsOpen s) (hd : ∀ i, DifferentiableOn ℂ (F i) s)
    (hr : 0 < R) (hs : closedBall x R ⊆ s) (h : UniformCauchySeqOn F L (closedBall x R)) :
    UniformCauchySeqOn (fun i => fderiv ℂ (F i)) L (ball x (R/2)) := by
  intro U hU
  obtain ⟨ε,hε,he⟩ := uniformity_basis_dist.mem_iff.mp hU
  let δ := (ε/2) * (R/2)
  have hδ : 0 < δ := mul_pos (half_pos hε) (half_pos hr)
  filter_upwards [h _ (uniformity_basis_dist.mem_of_mem hδ)] with ij hij
  intro z hz
  have ha : closedBall z (R/2) ⊆ s := (smaller_ball hz).trans hs
  have hn := mem_of_superset (closedBall_mem_nhds z (half_pos hr)) ha
  have hb : ∀ w ∈ closedBall z (R/2), ‖F ij.1 w - F ij.2 w‖ ≤ δ := by
    intro w hw
    rw [← dist_eq_norm]
    exact le_of_lt (hij w (smaller_ball hz hw))
  have hc := derivative_bound ho ((hd ij.1).sub (hd ij.2)) (half_pos hr) ha hb
  apply he
  change dist (fderiv ℂ (F ij.1) z) (fderiv ℂ (F ij.2) z) < ε
  rw [dist_eq_norm,← fderiv_sub ((hd _).differentiableAt hn) ((hd _).differentiableAt hn)]
  exact hc.trans_lt (by
    rw [show δ = (ε/2)*(R/2) from rfl,mul_div_cancel_right₀ _ (half_pos hr).ne']
    exact half_lt_self hε)

theorem derivative_limit [ProperSpace X] [L.NeBot] (ho : IsOpen s)
    (hd : ∀ i, DifferentiableOn ℂ (F i) s) (h : TendstoLocallyUniformlyOn F g L s) :
    DifferentiableOn ℂ g s ∧
      TendstoLocallyUniformlyOn (fun i => fderiv ℂ (F i)) (fderiv ℂ g) L s := by
  let G : X → X →L[ℂ] ℂ := fun x => limUnder L fun i => fderiv ℂ (F i) x
  have hG : TendstoLocallyUniformlyOn (fun i => fderiv ℂ (F i)) G L s := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε a ha
    obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds ha)
    have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedBall _ _)).mp (h.mono hs)
    have hc := derivative_cauchy ho hd hr hs hu.uniformCauchySeqOn
    have ht : TendstoUniformlyOn (fun i => fderiv ℂ (F i)) G L (ball a (r/2)) :=
      hc.tendstoUniformlyOn_of_tendsto (fun _ hz =>
        tendsto_nhds_limUnder (cauchy_iff_exists_le_nhds.mp (hc.cauchy_map hz)))
    exact ⟨_,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos hr)),
      Metric.tendstoUniformlyOn_iff.mp ht ε hε⟩
  have he (a : X) (ha : a ∈ s) : HasFDerivAt g (G a) a :=
    hasFDerivAt_of_tendsto_locally_uniformly_on' ho hG hd (fun _ hz => h.tendsto_at hz) ha
  refine ⟨fun a ha => (he a ha).differentiableAt.differentiableWithinAt,?_⟩
  exact hG.congr_right (fun {a} ha => (he a ha).fderiv.symm)

end TensorWightman.QFT.NormalFamily
