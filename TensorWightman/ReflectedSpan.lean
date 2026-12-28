module

public import TensorWightman.TruncatedRecovery

@[expose] public section

/-!
# Linear reconstruction from a single cut

A dense set of joint tests is obtained by taking finite combinations
of reflected tests, modulo tests invisible to translation-invariant
spectral distributions. Equicontinuity then yields a common finite
linear estimator for every member of a bounded family.
-/

noncomputable section
open Set Function Filter Topology
open scoped Real

namespace TensorWightman.QFT
open Profile Tube Multi JointVacuum EuclideanStates
open Lists (Cut)
open ComponentData (embed laplaceTest)
open Corr (SpaceTest)

variable {n m l : ℕ} {I : Type}

namespace JointVacuum

def Invisible (F : JointTest l) : Prop :=
  ∀ T : Functional l, ShiftInvariant T → TailSupport T → T F = 0

def reflectedTest (C : Cut n m l) (V : Window n) (W : Window m) (p : V.Nodes × W.Nodes) :=
  laplaceTest (C.fuse (delta n (embed p.1.val)) (delta m (embed p.2.val)))

def reflectedGenerators (C : Cut n m l) (V : Window n) (W : Window m) : Set (JointTest l) :=
  {F | Invisible F ∨ F ∈ range (reflectedTest C V W)}

theorem reflected_dense (C : Cut n m l) (V : Window n) (W : Window m) :
    Dense (Submodule.span ℂ (reflectedGenerators C V W) : Set (JointTest l)) := by
  apply Tests.dense_of_zero
  intro T ht
  have hi : ShiftInvariant T := by
    intro a F
    rw [← sub_eq_zero,← map_sub]
    exact ht _ (Or.inl fun U hu _ => by rw [map_sub,hu,sub_self])
  have hs : TailSupport T := by
    intro f hf he
    exact ht (toPosition l f) (Or.inl fun U _ hu => hu f hf he)
  apply reflected_injective (U := 0) C V W hi (fun _ _ => rfl) hs (fun _ _ _ => rfl)
  intro q hq p hp
  exact ht _ (Or.inr (mem_range_self (f := reflectedTest C V W) (⟨q,hq⟩,⟨p,hp⟩)))

/-- A finite sum common to the whole bounded family. -/
theorem reflected_approximation (C : Cut n m l) (V : Window n) (W : Window m)
    (A : I → Functional l) (hi : ∀ a, ShiftInvariant (A a)) (hs : ∀ a, TailSupport (A a))
    (hb : ∀ f : Fin l → SpaceTest, Schwartz.BoundedAt A (product f))
    (F : JointTest l) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : (V.Nodes × W.Nodes) →₀ ℂ, ∀ a,
      ‖A a F - ∑ p ∈ c.support, c p * A a (reflectedTest C V W p)‖ < ε := by
  obtain ⟨p,hp,hb'⟩ := Schwartz.test_bound A (product_bound A hb)
  have ho : IsOpen {G | p (F - G) < ε} :=
    isOpen_lt (hp.comp (continuous_const.sub continuous_id)) continuous_const
  obtain ⟨G,hG,hg⟩ := (reflected_dense C V W).exists_mem_open ho
    ⟨F,by simp [hε]⟩
  let v := fun (b : V.Nodes × W.Nodes) (a : I) => A a (reflectedTest C V W b)
  let M := LinearMap.range (Finsupp.linearCombination ℂ v)
  have hm : (fun a => A a G) ∈ M := by
    refine TensorWightman.span_induction (p := fun B => (fun a => A a B) ∈ M) hG ?_ ?_ ?_ ?_
    · rintro H (hh|⟨b,rfl⟩)
      · rw [show (fun a => A a H) = 0 from funext fun a => hh _ (hi a) (hs a)]
        exact M.zero_mem
      exact ⟨Finsupp.single b 1,by rw [Finsupp.linearCombination_single,one_smul]⟩
    · simp only [map_zero]
      exact M.zero_mem
    · intro B D hB hD
      simp only [map_add]
      exact M.add_mem hB hD
    intro z B hB
    simp only [map_smul]
    exact M.smul_mem z hB
  obtain ⟨c,hc⟩ := hm
  refine ⟨c,fun a => ?_⟩
  have e := congrFun hc a
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,v] at e
  rw [e,← map_sub]
  exact (hb' _ a).trans_lt hg

end JointVacuum
end TensorWightman.QFT
