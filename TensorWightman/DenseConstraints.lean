module

public import TensorWightman.PacketConstraints

@[expose] public section

/-!
# Extending assignments on a countable dense collection

The triangle inequalities here compare values on the chosen dense tests
with a fixed bound on a residual test. Neither the sum nor a scalar multiple
of two dense tests has to belong to the collection.
-/

noncomputable section
open Function Filter Set Topology
open scoped Real ComplexConjugate Classical

namespace TensorWightman.QFT.ComponentData.FiniteTests
open Profile Tube Reconstruction JointVacuum Constraints Testing

variable {n : ℕ} {b : Budget} {u : ℕ → ℂ}

lemma Budget.bound_zero (b : Budget) : b.bound (0 : JointTest n) = 0 := by
  simp only [Budget.bound,map_zero,mul_zero]

theorem Budget.vanish {f : ℕ → JointTest n} {v : ℕ → ℂ} {z : ℂ}
    (hf : Tendsto f atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 z))
    (he : ∀ k, ‖v k‖ ≤ b.bound (f k)) : z = 0 := by
  apply norm_le_zero_iff.mp
  have ht := ((b.continuous (n := n)).tendsto 0).comp hf
  rw [b.bound_zero] at ht
  exact le_of_tendsto_of_tendsto hv.norm ht (Eventually.of_forall he)

structure Coherent (n : ℕ) (b : Budget) (u : ℕ → ℂ) : Prop where
  bound : ∀ a, ‖u a‖ ≤ b.bound (test n a)
  difference : ∀ a d, ‖u a - u d‖ ≤ b.bound (test n a - test n d)
  addition : ∀ a d e, ‖u a - u d - u e‖ ≤ b.bound (test n a - test n d - test n e)
  scalar : ∀ a d (c : ℚ × ℚ), ‖u a - rationalComplex c * u d‖ ≤
    b.bound (test n a - rationalComplex c • test n d)

theorem Coherent.limit (h : Coherent n b u) {F : JointTest n} {s : ℕ → ℕ}
    (hs : Tendsto (fun j => test n (s j)) atTop (𝓝 F)) :
    ∃ z : ℂ, Tendsto (fun j => u (s j)) atTop (𝓝 z) := by
  apply cauchySeq_tendsto_of_complete
  rw [cauchySeq_iff_tendsto_dist_atTop_0,← prod_atTop_atTop_eq]
  have he := (hs.comp (tendsto_fst (g := (atTop : Filter ℕ)))).sub
    (hs.comp (tendsto_snd (f := (atTop : Filter ℕ))))
  rw [sub_self] at he
  have ht := ((b.continuous (n := n)).tendsto 0).comp he
  rw [b.bound_zero] at ht
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) ht
  rw [dist_eq_norm]
  exact h.difference _ _

theorem Coherent.extend (h : Coherent n b u) :
    ∃ T : Functional n, (∀ F, ‖T F‖ ≤ b.bound F) ∧
      ∀ (F : JointTest n) (z : ℂ), (∀ j, ‖z - u j‖ ≤ b.bound (F - test n j)) → T F = z := by
  choose s hs using (tests_approximate (n := n))
  choose t ht using fun F => h.limit (hs F)
  have hb (F) : ‖t F‖ ≤ b.bound F :=
    le_of_tendsto_of_tendsto (ht F).norm (((b.continuous (n := n)).tendsto F).comp (hs F))
      (Eventually.of_forall fun _ => h.bound _)
  let T : JointTest n →ₗ[ℂ] ℂ := {
    toFun := t
    map_add' := by
      intro F G
      have hf := ((hs (F+G)).sub (hs F)).sub (hs G)
      rw [add_sub_cancel_left,sub_self] at hf
      have e := Budget.vanish (b := b) hf (((ht (F+G)).sub (ht F)).sub (ht G))
        (fun _ => h.addition _ _ _)
      exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp e)
    map_smul' := by
      intro c F
      obtain ⟨q,hq⟩ := complex_sequence c
      have hf := (hs (c • F)).sub (hq.smul (hs F))
      rw [sub_self] at hf
      exact sub_eq_zero.mp (Budget.vanish (b := b) hf ((ht (c • F)).sub (hq.mul (ht F)))
        (fun _ => h.scalar _ _ _)) }
  have hc : Continuous T := by
    apply continuous_of_continuousAt_zero T
    rw [ContinuousAt,map_zero,Metric.tendsto_nhds]
    intro ε hε
    have h0 := (b.continuous (n := n)).tendsto 0
    rw [b.bound_zero] at h0
    filter_upwards [h0.eventually (gt_mem_nhds hε)] with F hF
    rw [dist_zero_right]
    exact (hb F).trans_lt hF
  refine ⟨⟨T,hc⟩,hb,fun F z hz => ?_⟩
  have hf := (tendsto_const_nhds (x := F)).sub (hs F)
  rw [sub_self] at hf
  exact (sub_eq_zero.mp (Budget.vanish (b := b) hf
    ((tendsto_const_nhds (x := z)).sub (ht F)) (fun _ => hz _))).symm

end TensorWightman.QFT.ComponentData.FiniteTests
