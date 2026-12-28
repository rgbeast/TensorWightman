module

public import TensorWightman.ProductBounds

@[expose] public section

/-!
# Constructing tempered limits from scalar observations

The convergent sequences form a closed subspace of the bounded
sequences. A dense family of joint tests suffices for convergence
under the pointwise bounds on products. An alternative hypothesis
of convergence on products already supplies the bounds.
-/

noncomputable section
open Function Filter Set Topology
open scoped Real BoundedContinuousFunction

namespace TensorWightman.QFT.Schwartz

def convergent : Submodule ℂ Sequences where
  carrier := {u | ∃ z, Tendsto (fun i => u i) atTop (𝓝 z)}
  zero_mem' := ⟨0,tendsto_const_nhds⟩
  add_mem' := by
    rintro f g ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x+y,hx.add hy⟩
  smul_mem' := by
    rintro c f ⟨x,hx⟩
    exact ⟨c • x,tendsto_const_nhds.smul hx⟩

lemma convergent_closed : IsClosed (convergent : Set Sequences) := by
  apply isClosed_of_closure_subset
  intro u hu
  have hc : CauchySeq (fun i => u i) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    have hp : 0 < ε/3 := by positivity
    obtain ⟨v,hv,hd⟩ := Metric.mem_closure_iff.mp hu _ hp
    obtain ⟨x,hx⟩ := hv
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hx.cauchySeq _ hp
    refine ⟨N,fun m hm n hn => ?_⟩
    have h1 : dist (u m) (v m) < ε/3 := lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist (f := u) (g := v) m) hd
    have h2 : dist (v n) (u n) < ε/3 :=
      lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist (f := v) (g := u) n) (by rw [dist_comm v u]; exact hd)
    have h3 : dist (v m) (v n) < ε/3 := hN m hm n hn
    linarith [dist_triangle (u m) (v m) (u n),dist_triangle (v m) (v n) (u n)]
  exact cauchySeq_tendsto_of_complete hc

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem assemble_limit (A : S P →L[ℂ] Sequences) (h : ∀ f, A f ∈ convergent) :
    ∃ W : S P →L[ℂ] ℂ, ∀ f, Tendsto (fun i => A f i) atTop (𝓝 (W f)) := by
  have he (f : S P) : ∃ z, Tendsto (fun i => A f i) atTop (𝓝 z) := h f
  choose w hw using he
  let T : S P →ₗ[ℂ] ℂ := {
    toFun := w
    map_add' := by
      intro f g
      refine tendsto_nhds_unique (hw _) ?_
      rw [map_add]
      exact (hw f).add (hw g)
    map_smul' := by
      intro c f
      refine tendsto_nhds_unique (hw _) ?_
      rw [_root_.map_smul]
      exact tendsto_const_nhds.smul (hw f) }
  refine ⟨⟨T,?_⟩,hw⟩
  apply continuous_of_continuousAt_zero T
  rw [ContinuousAt,map_zero,Metric.tendsto_nhds]
  intro ε hε
  have ht : Tendsto (fun f => ‖A f‖) (𝓝 0) (𝓝 0) := by
    simpa using! A.continuous.norm.tendsto 0
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with f hf
  rw [dist_zero_right]
  have hb : ‖w f‖ ≤ ‖A f‖ :=
    le_of_tendsto (hw f).norm (Eventually.of_forall (A f).norm_coe_le_norm)
  exact lt_of_le_of_lt hb hf

end TensorWightman.QFT.Schwartz

namespace TensorWightman.QFT.JointVacuum
open Schwartz Corr

variable {n : ℕ} (T : ℕ → JointTest n →L[ℂ] ℂ)

theorem limit_of_dense {J : Type} (p : J → JointTest n)
    (hd : Dense (Submodule.span ℂ (range p) : Set (JointTest n)))
    (hb : ∀ f, BoundedAt T (product f))
    (hp : ∀ j, ∃ z, Tendsto (fun a => T a (p j)) atTop (𝓝 z)) :
    ∃ W : JointTest n →L[ℂ] ℂ, ∀ F, Tendsto (fun a => T a F) atTop (𝓝 (W F)) := by
  obtain ⟨A,hA⟩ := collect T (product_bound T hb)
  have he : Submodule.span ℂ (range p) ≤ convergent.comap A.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change ∃ z, Tendsto (fun a => A (p j) a) atTop (𝓝 z)
    simp_rw [hA]
    exact hp j
  have hs : ∀ F, A F ∈ convergent := fun F =>
    closure_minimal (show (Submodule.span ℂ (range p) : Set (JointTest n)) ⊆
      A ⁻¹' (convergent : Set Sequences) from he)
      (convergent_closed.preimage A.continuous) (hd F)
  obtain ⟨W,hW⟩ := assemble_limit A hs
  simp_rw [hA] at hW
  exact ⟨W,hW⟩

theorem limit_of_products
    (hp : ∀ f, ∃ z, Tendsto (fun a => T a (product f)) atTop (𝓝 z)) :
    ∃ W : JointTest n →L[ℂ] ℂ, ∀ F, Tendsto (fun a => T a F) atTop (𝓝 (W F)) := by
  have hb (f : Fin n → SpaceTest) : BoundedAt T (product f) := by
    obtain ⟨z,hz⟩ := hp f
    obtain ⟨C,hC⟩ := hz.norm.bddAbove_range
    exact ⟨C,fun i => hC ⟨i,rfl⟩⟩
  exact limit_of_dense T (bumps n 0) (bumps_dense n 0) hb (fun _ => hp _)

end TensorWightman.QFT.JointVacuum
