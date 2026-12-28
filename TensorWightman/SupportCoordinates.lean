module

public import TensorWightman.ForwardCone

@[expose] public section

/-!
# Undoing the Fourier change to lowered suffix momenta
-/

noncomputable section
open Set Function Filter Topology

namespace TensorWightman.QFT.Forward
open Profile Tube Multi JointVacuum
open Wightman.System (lower flip)

variable {n : ℕ} {J : Set (Fin n)} {T : Functional n}

lemma Supported.return_to_momenta (h : Supported J T) {S : Set (Points n)}
    (hs : MapsTo ((lower n).trans (Lists.gaps n).symm) (carrier J) S) :
    Carriers.OnCompact S (T.comp (toPosition n).toContinuousLinearMap) := by
  intro f hf hz
  let e := (lower n).trans (Lists.gaps n).symm
  have hc : HasCompactSupport ⇑(flip n (Lists.push n f)) := hf.comp_homeomorph e.toHomeomorph
  have hu : ∀ p ∈ carrier J, ⇑(flip n (Lists.push n f)) =ᶠ[𝓝 p] (fun _ => 0) :=
    fun p hp => (hz _ (hs hp)).comp_tendsto (e.continuous.tendsto p)
  have he := h _ hc hu
  rw [relative_apply,Wightman.System.flip_flip,Lists.pull_push] at he
  exact he

lemma undo_lower (p : Points n) :
    Lists.sums (((lower n).trans (Lists.gaps n).symm) p) = lower n p :=
  (Lists.gaps n).apply_symm_apply _

theorem Supported.tails (h : Supported J T) : TailSupport T := by
  apply h.return_to_momenta
  intro p hp
  rw [futureTails,mem_ofPred_eq,undo_lower]
  exact fun i => Corr.down_future (hp.1 i) 0

theorem Supported.conserved (h : Supported (afterFirst n) T) :
    Carriers.OnCompact (conservedCone n) (T.comp (toPosition n).toContinuousLinearMap) := by
  apply h.return_to_momenta
  intro p hp
  rw [conservedCone,mem_ofPred_eq,undo_lower]
  refine ⟨?_,fun i => Corr.down_future (hp.1 i) 0⟩
  cases n with
  | zero => exact Finset.sum_of_isEmpty _
  | succ n =>
    rw [← Lists.sums_zero,undo_lower]
    change ((p 0).1,-(p 0).2) = (0:Four)
    rw [hp.2 _ (by simp [afterFirst])]
    simp

theorem tails_iff : TailSupport T ↔ Supported univ T :=
  ⟨full_support,Supported.tails⟩

theorem conserved_iff :
    Carriers.OnCompact (conservedCone n) (T.comp (toPosition n).toContinuousLinearMap) ↔
      Supported (afterFirst n) T :=
  ⟨conserved_support,Supported.conserved⟩

end TensorWightman.QFT.Forward
