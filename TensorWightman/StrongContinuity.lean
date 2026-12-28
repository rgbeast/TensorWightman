module

public import TensorWightman.FrameTopology
public import TensorWightman.OperatorEquivalence

@[expose] public section

/-!
# Strong continuity of the full Poincaré representation

Separate temperedness on words, algebraic covariance and a regular
label action imply strong continuity. No spectral hypothesis, locality
or vacuum isolation enters the argument for cyclic actions.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace

namespace TensorWightman.QFT
open Profile Wightman
open Corr (SpaceTest)

variable {L : Type} [AddCommGroup L] [Module ℂ L]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace Reconstruction
variable {W : Functionals L} {R : Labels L}

theorem Functionals.continuous_action (W : Functionals L) (hr : R.Regular) (l r : Words L) :
    Continuous (fun g : Frame => W.W (l ++ R.act g r)) := by
  induction r generalizing l with
  | nil => exact continuous_const (X := Frame) (y := W.W (l ++ []))
  | cons a r ih =>
    rcases a with ⟨u,f⟩
    have h (v : L) : Continuous (fun g : Frame => W.W (l ++ (v,g.onTest f)::R.act g r)) := by
      let A (t : SpaceTest) (g : Frame) := W.W (l ++ (v,t)::R.act g r)
      have ha (t s : SpaceTest) (g : Frame) : A (t+s) g = A t g + A s g := by
        simp only [A,W.at_slot,map_add]
      have hc (t : SpaceTest) : Continuous (A t) := by
        simpa [A] using! ih (l ++ [(v,t)])
      have hj := Products.joint (A := A) ha (fun g => W.tempered l (R.act g r) v) hc
      exact hj.comp ((Frame.continuous_test f).prodMk continuous_id)
    obtain ⟨p⟩ := hr u
    refine (continuous_finsetSum Finset.univ (fun j _ =>
      ((p.continuous j).comp Frame.continuous_lin).smul (h (p.v j)))).congr ?_
    intro g
    rw [R.act_cons,Labels.onLabel,p.expand]
    simp only [W.at_slot,map_sum,map_smul,sum_apply,
      smul_apply,Pi.smul_apply',comp_apply]

namespace Cyclic
variable [CompleteSpace E] (V : Cyclic W.kernel E)
    (h : W.Covariant R) (hr : R.Regular)

lemma dist_action (g : Frame) (u v : E) : dist (V.action h g u) (V.action h g v) = dist u v := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub,V.norm]

include hr in
lemma continuous_word (l : Words L) : Continuous (fun g => V.action h g (V.ket l)) := by
  have ht (k : Words L) : Continuous (fun g => ⟪V.ket k,V.action h g (V.ket l)⟫_ℂ) := by
    simp_rw [V.action_apply,V.gram]
    exact W.continuous_action hr _ _
  refine continuous_iff_continuousAt.mpr (fun a => ?_)
  have hc : Continuous (fun g => ⟪V.action h a (V.ket l),V.action h g (V.ket l)⟫_ℂ) := by
    rw [V.action_apply]
    exact ht _
  have hd : Continuous (fun g => ‖V.action h a (V.ket l) - V.action h g (V.ket l)‖) := by
    refine (Continuous.sqrt (((continuous_const (y := ‖V.ket l‖^2)).sub
        ((continuous_const (y := 2)).mul (Complex.continuous_re.comp hc))).add
          (continuous_const (y := ‖V.ket l‖^2)))).congr ?_
    intro g
    conv_rhs => rw [← Real.sqrt_sq (norm_nonneg _),norm_sub_sq (𝕜 := ℂ),V.norm,V.norm]
    rfl
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [sub_self,norm_zero,norm_sub_rev (V.action h a (V.ket l))] using! hd.tendsto a

include hr in
theorem strong_poincare (u : E) : Continuous (fun g => V.action h g u) := by
  have he (v : E) (hv : v ∈ V.domain) : Continuous (fun g => V.action h g v) := by
    refine TensorWightman.span_induction
      (p := fun x => Continuous (fun g => V.action h g x)) hv ?_ ?_ ?_ ?_
    · rintro _ ⟨l,rfl⟩
      exact V.continuous_word h hr l
    · simp only [map_zero]
      exact continuous_const
    · intro x y hx hy
      simp only [map_add]
      exact hx.add hy
    · intro c x hx
      simp only [map_smul]
      exact continuous_const.smul hx
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  obtain ⟨v,hv,hD⟩ := Metric.dense_iff.mp V.total u (ε/3) (by positivity)
  have h₁ := Metric.mem_ball.mp hv
  filter_upwards [Metric.continuousAt_iff'.mp (he v hD).continuousAt (ε/3) (by positivity)] with y hy
  apply (dist_triangle4 _ (V.action h y v) (V.action h x v) _).trans_lt
  rw [V.dist_action,V.dist_action,dist_comm u v]
  linarith

include hr in
theorem joint_poincare : Continuous (fun p : Frame × E => V.action h p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨g,u⟩
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  filter_upwards [Metric.continuousAt_iff'.mp
      (((V.strong_poincare h hr u).comp (continuous_fst (Y := E))).continuousAt
        (x := (g,u))) (ε/2) (by positivity),
    Metric.continuousAt_iff'.mp (continuous_snd.continuousAt (x := (g,u))) (ε/2)
      (by positivity)] with p ha hb
  apply (dist_triangle _ (V.action h p.1 u) _).trans_lt
  rw [V.dist_action]
  exact add_halves ε ▸ add_lt_add hb ha

end Cyclic
end Reconstruction

namespace JointVacuum.Model.Realizes
open Reconstruction

variable {S : Distributions L} {M : Model L} {R : Labels L}

theorem strong_poincare (h : M.Realizes S R) (hr : R.Regular) (u : M.Space) :
    Continuous (fun g => M.poincare g u) := by
  simp_rw [← h.action_eq]
  exact h.cyclic.strong_poincare h.conditions.covariant hr u

theorem joint_poincare (h : M.Realizes S R) (hr : R.Regular) :
    Continuous (fun p : Frame × M.Space => M.poincare p.1 p.2) := by
  simp_rw [← h.action_eq]
  exact h.cyclic.joint_poincare h.conditions.covariant hr

end JointVacuum.Model.Realizes
end TensorWightman.QFT
