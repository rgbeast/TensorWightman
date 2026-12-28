module

public import TensorWightman.DifferenceSpectrum
public import TensorWightman.FlatSupport
public import TensorWightman.GapCriterion

@[expose] public section

/-!
# Pointwise versions of the spectrum and locality tests

The cone here is the product in reduced momenta. No pointwise test is
made on the zero-total hypersurface. For locality we include Schwartz
functions whose closed support touches the light cone, provided their
nonzero values are spacelike.
-/

noncomputable section
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Tube JointVacuum

variable {n : ℕ}

private lemma approach_from_inside {X : Type} [TopologicalSpace X] {A : Set X} {x : X}
    (p : ℝ → X) (hc : Continuous p) (h0 : p 0 = x) (hi : ∀ t, 0 < t → p t ∈ interior A) :
    x ∈ closure (interior A) := by
  subst x
  apply mem_closure_of_tendsto ((hc.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact hi t ht

theorem causal_dense_interior (n : ℕ) : causal n ⊆ closure (interior (causal n)) := by
  intro p hp
  let v (t : ℝ) : Points n := fun i => ((p i).1+t,(p i).2)
  apply approach_from_inside v (by dsimp only [v]; fun_prop) (by ext i <;> simp [v])
  intro t ht
  let U := {x : Points n | ∀ i, 0 < (x i).1 ∧ 0 < mink (x i) (x i)}
  have hu : IsOpen U := by
    dsimp only [U]
    rw [ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    apply IsOpen.inter (s := {x : Points n | 0 < (x i).1})
      (t := {x : Points n | 0 < mink (x i) (x i)})
    · exact isOpen_lt continuous_const (by fun_prop)
    exact isOpen_lt continuous_const (by unfold mink Pairing.dot; fun_prop)
  have he : v t ∈ U := by
    intro i
    obtain ⟨ha,hb⟩ := hp i
    refine ⟨add_pos_of_nonneg_of_pos ha ht,?_⟩
    simp only [v,mink] at hb ⊢
    nlinarith
  exact mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (hu.mem_nhds he) fun x hx i => ⟨(hx i).1.le,(hx i).2.le⟩)

theorem nonspacelike_dense_interior (k : Fin (n+1)) :
    (spacelike k)ᶜ ⊆ closure (interior (spacelike k)ᶜ) := by
  intro x hx
  let d := x k.castSucc - x k.succ
  have hd : 0 ≤ Last.square d := le_of_not_gt hx
  let s : ℝ := if 0 ≤ d 3 then 1 else -1
  let e₀ : H4 := WithLp.toLp 2 ![0,0,0,s]
  let v : Positions (n+2) := fun i => if i = k.castSucc then e₀ else 0
  apply approach_from_inside (fun t : ℝ => x + t • v) (by fun_prop) (by simp)
  intro t ht
  have hs : Continuous Last.square :=
    ((show Continuous (fun p : H4 => p 3) by fun_prop).pow 2).sub
      (Cluster.spaceMap.continuous.norm.pow 2)
  let U := {y : Positions (n+2) | 0 < Last.square (y k.castSucc - y k.succ)}
  have hu : IsOpen U :=
    isOpen_lt continuous_const (hs.comp ((continuous_apply k.castSucc).sub (continuous_apply k.succ)))
  have he : x + t • v ∈ U := by
    have e : (x + t • v) k.castSucc - (x + t • v) k.succ =
        d + t • e₀ := by
      simp [v,d,show k.succ ≠ k.castSucc from Fin.ne_of_val_ne (by simp)]
      abel
    change 0 < Last.square ((x + t • v) k.castSucc - (x + t • v) k.succ)
    rw [e]
    rw [Last.square,Last.magnitude] at hd ⊢
    change 0 < (d 3 + t*s)^2 - ((d 0 + t*0)*(d 0 + t*0) +
      (d 1 + t*0)*(d 1 + t*0) + (d 2 + t*0)*(d 2 + t*0))
    by_cases h : 0 ≤ d 3
    · rw [show s = 1 from ite_eq_left h]
      nlinarith
    rw [show s = -1 from ite_eq_right h]
    nlinarith
  exact mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (hu.mem_nhds he) fun y hy => not_lt.mpr
      (show 0 < Last.square (y k.castSucc - y k.succ) from hy).le)

namespace JointVacuum

theorem coneSupport_iff {w : Functional n} :
    ConeSupport w ↔ ∀ F : RawTest n, (∀ p ∈ causal n, F p = 0) → w (toPosition n F) = 0 :=
  Carriers.onCompact_iff_pointwise (causal_dense_interior n)

/-- A functional on a single adjacent pair of test slots. -/
theorem swap_iff (k : Fin (n+1)) (T S : Functional (n+2)) :
    (∀ F : JointTest (n+2), HasCompactSupport ⇑F → tsupport F ⊆ spacelike k →
      T F = S (permute (adjacent k) F)) ↔
    (∀ F : JointTest (n+2), (∀ x, F x ≠ 0 → x ∈ spacelike k) → T F = S (permute (adjacent k) F)) := by
  constructor
  · intro h F hz
    let W := T - S.comp (permute (adjacent k))
    have hc : Carriers.OnCompact (spacelike k)ᶜ W := by
      intro G hg he
      apply sub_eq_zero.mpr
      apply h G hg
      intro x hx
      by_contra hn
      exact (notMem_tsupport_iff_eventuallyEq.mpr (he x hn)) hx
    apply sub_eq_zero.mp
    exact hc.pointwise (nonspacelike_dense_interior k)
      (f := F) fun x hx => Classical.byContradiction fun hn => hx (hz x hn)
  intro h F _ hs
  exact h F fun _ hx => hs (subset_tsupport _ hx)

end JointVacuum

namespace ComponentData
open Fields (Index)

variable {Tag : Type} {r : Tag → ℕ} {D : Kernels r}

def PointwiseLocal (D : Kernels r) : Prop :=
  ∀ {n : ℕ} (i : Fin (n+2) → Index r) (k : Fin (n+1)) (F : JointTest (n+2)),
    (∀ x, F x ≠ 0 → x ∈ spacelike k) →
    D i F = D (i ∘ adjacent k) (permute (adjacent k) F)

theorem Data.pointwise_iff (X : Data r) : X.Local ↔ PointwiseLocal X.D := by
  constructor
  · intro h n i k
    exact (swap_iff k _ _).mp (h i k)
  intro h n i k
  exact (swap_iff k _ _).mpr (h i k)

theorem Kinematics.pointwise_local (h : Kinematics D) : PointwiseLocal D :=
  h.data.pointwise_iff.mp h.locality

end ComponentData
end TensorWightman.QFT
