module

public import TensorWightman.Convolution
public import TensorWightman.Cluster

@[expose] public section

/-!
# Distributional locality from separated smeared fields

Global density of products alone would lose support information.
Convolution with a shrinking product mollifier tests the distribution
on compact boxes inside an open set. A cutoff argument then handles
Schwartz tests of unbounded support.
-/

noncomputable section
open MeasureTheory Function Set Filter Topology Metric
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.JointVacuum
open Profile Tube Wightman Reconstruction
open Corr (SpaceTest)

variable {n : ℕ} {U : Set (Positions n)}

def probes (x : Positions n) (k : ℕ) : Fin n → SpaceTest :=
  fun i => shiftTest (x i) (Multi.localTest 0 k)

lemma probes_product (x : Positions n) (k : ℕ) :
    translateTest x (Multi.productTest 0 k) = product (probes x k) := by
  apply SchwartzMap.ext
  intro y
  simp only [translateTest_apply,Multi.product_local,product_apply,probes,shift_value,Pi.sub_apply,
    Pi.zero_apply]

lemma probes_small {x : Positions n} {k : ℕ} {i : Fin n} {y : H4}
    (hy : y ∈ tsupport (probes x k i)) : dist y (x i) ≤ 1 / (k + 1 : ℝ) := by
  have he := Multi.localized (Cluster.shift_support (x i) (Multi.localTest 0 k) hy)
  rwa [dist_zero_right,← dist_eq_norm] at he

lemma probes_compact (x : Positions n) (k : ℕ) (i : Fin n) :
    HasCompactSupport ⇑(probes x k i) :=
  (isCompact_closedBall (x i) (1 / (k+1 : ℝ))).of_isClosed_subset
    isClosed_closure (fun _ hy => mem_closedBall.mpr (probes_small hy))

theorem vanishes_on_open (T : JointTest n →L[ℂ] ℂ) (hu : IsOpen U)
    (ht : ∀ x (k : ℕ), closedBall x (1 / (k+1 : ℝ)) ⊆ U → T (product (probes x k)) = 0)
    (F : JointTest n) (hf : tsupport F ⊆ U) : T F = 0 := by
  have hc : Carriers.OnCompact Uᶜ T := by
    intro G hg hz
    have hsub : tsupport G ⊆ U := by
      intro x hx
      by_contra hn
      exact (notMem_tsupport_iff_eventuallyEq.mpr (hz x hn)) hx
    obtain ⟨δ,hδ,hs⟩ := hg.exists_thickening_subset_open hu hsub
    have hzero : (fun k => T (smooth (Multi.productTest 0 k) G)) =ᶠ[atTop] fun _ => 0 := by
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)]
        with k hk
      rw [smooth_comm,smooth_apply]
      apply integral_eq_zero_of_ae
      filter_upwards with x
      change G x * T (translateTest x (Multi.productTest 0 k)) = 0
      by_cases hx : G x = 0
      · rw [hx,zero_mul]
      have hb : closedBall x (1 / (k+1 : ℝ)) ⊆ U := by
        intro y hy
        exact hs (mem_thickening_iff.mpr ⟨x,subset_tsupport G hx,(mem_closedBall.mp hy).trans_lt hk⟩)
      rw [probes_product,ht x k hb,mul_zero]
    exact tendsto_nhds_unique (mollifier_limit T G) (tendsto_const_nhds.congr' hzero.symm)
  refine (germ_eq hc hu.isClosed_compl (f := F) (g := 0) ?_).trans (map_zero _)
  intro x hx
  exact notMem_tsupport_iff_eventuallyEq.mp fun h => hx (hf h)

lemma spacelike_open (k : Fin (n+1)) : IsOpen (spacelike k) := by
  have hs : Continuous Last.square := by
    unfold Last.square
    exact ((show Continuous (fun x : H4 => x 3) by fun_prop).pow 2).sub
      (Cluster.spaceMap.continuous.norm.pow 2)
  exact isOpen_lt (hs.comp ((continuous_apply k.castSucc).sub (continuous_apply k.succ)))
    continuous_const

lemma probes_separate {k : Fin (n+1)} {x : Positions (n+2)} {j : ℕ}
    (h : closedBall x (1 / (j+1 : ℝ)) ⊆ spacelike k) :
    Separate (probes x j k.castSucc) (probes x j k.succ) := by
  intro y hy z hz
  let q := update (update x k.castSucc y) k.succ z
  have hk : k.castSucc ≠ k.succ := by
    intro he
    have hv := congrArg Fin.val he
    exact Nat.ne_of_lt (Nat.lt_succ_self k.val) hv
  have hq : q ∈ closedBall x (1 / (j+1 : ℝ)) := by
    apply mem_closedBall.mpr
    apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    by_cases hi : i = k.succ
    · subst i
      rw [show q k.succ = z from update_self _ _ _]
      exact probes_small hz
    dsimp only [q]
    rw [update_of_ne hi]
    by_cases hi' : i = k.castSucc
    · subst i
      rw [update_self]
      exact probes_small hy
    rw [update_of_ne hi',dist_self]
    positivity
  have he : Last.square (q k.castSucc - q k.succ) < 0 := h hq
  simpa only [q,update_of_ne hk,update_self] using! he

/-- To check joint locality it suffices to check separated, compact
products in the two distinguished slots. -/
theorem local_ext (k : Fin (n+1)) (T : JointTest (n+2) →L[ℂ] ℂ)
    (ht : ∀ f : Fin (n+2) → SpaceTest, HasCompactSupport ⇑(f k.castSucc) →
      HasCompactSupport ⇑(f k.succ) → Separate (f k.castSucc) (f k.succ) → T (product f) = 0)
    (F : JointTest (n+2)) (hf : tsupport F ⊆ spacelike k) : T F = 0 :=
  vanishes_on_open T (spacelike_open k) (fun x j h =>
    ht _ (probes_compact x j _) (probes_compact x j _) (probes_separate h)) F hf

end TensorWightman.QFT.JointVacuum
