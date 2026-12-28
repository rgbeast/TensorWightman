module

public import TensorWightman.FiniteConvergence

@[expose] public section

/-!
# Reflected uniqueness with a fixed insertion

Fix a single spacetime point in a nonempty left block. Only the other
coordinates have to be sampled in the open windows. The right block
can be empty. In particular a two-point function needs one fixed row.
-/

set_option autoImplicit false
noncomputable section
open Function Set Filter Topology
open scoped Real

namespace TensorWightman.QFT.JointVacuum
open Profile Tube Multi EuclideanStates
open ComponentData (RationalPoints embed sample_sequence laplaceTest)
open Lists (Cut)
open Corr (SpaceTest)
open Schwartz (BoundedAt)

variable {n m l : ℕ} {T U : Functional l} {I : Type} {L : Filter I}

def pin (k : Fin n) (a : Four) (x : Points n) : Points n :=
  fun i => if i = k then a else x i

lemma pin_continuous (k : Fin n) (a : Four) : Continuous (pin k a) := by
  apply continuous_pi
  intro i
  by_cases hi : i = k
  · simp only [pin,ite_eq_left hi]
    exact continuous_const
  · simp only [pin,ite_eq_right hi]
    exact continuous_apply i

lemma pin_eq {k : Fin n} {a : Four} {x : Points n} (h : x k = a) : pin k a x = x := by
  funext i
  by_cases e : i = k
  · subst i
    simp [pin,h]
  · simp [pin,e]

/-- Selecting a point anywhere in the left window removes one four-vector
from the varying sample coordinates. -/
theorem pinned_injective (C : Cut n m l) (V : Window n) (W : Window m)
    (k : Fin n) {x : Points n} (hx : x ∈ V.region)
    (it : ShiftInvariant T) (iu : ShiftInvariant U) (ht : TailSupport T) (hu : TailSupport U)
    (he : ∀ q : RationalPoints n, pin k (x k) (embed q) ∈ V.region →
      ∀ p : RationalPoints m, embed p ∈ W.region →
      QFT.value (relative T) (C.fuse (delta n (pin k (x k) (embed q))) (delta m (embed p))) =
      QFT.value (relative U) (C.fuse (delta n (pin k (x k) (embed q))) (delta m (embed p)))) :
    T = U := by
  have eq (u : Points n) (v : Points m) (eu : u k = x k)
      (hu' : u ∈ V.region) (hv : v ∈ W.region) :
      anchored T (C.reflectJoin (u,v)) = anchored U (C.reflectJoin (u,v)) := by
    obtain ⟨q,hq⟩ := sample_sequence u
    obtain ⟨p,hp⟩ := sample_sequence v
    have hq' := ((pin_continuous k (x k)).tendsto u).comp hq
    rw [pin_eq eu] at hq'
    have hz := C.reflectJoin_ordered (V.inside hu') (W.inside hv)
    have hw := (C.reflectJoin.continuous.tendsto (u,v)).comp (hq'.prodMk_nhds hp)
    have hT := (anchored_continuousAt T hz).tendsto.comp hw
    have hU := (anchored_continuousAt U hz).tendsto.comp hw
    refine tendsto_nhds_unique (hT.congr' ?_) hU
    filter_upwards [hq'.eventually (V.isOpen.eventually_mem hu'),
      hp.eventually (W.isOpen.eventually_mem hv)] with j hj hk
    change anchored T (C.reflectJoin (pin k (x k) (embed (q j)),embed (p j))) =
      anchored U (C.reflectJoin (pin k (x k) (embed (q j)),embed (p j)))
    rw [anchored,anchored,C.reflectJoin_gaps]
    exact he (q j) hj (p j) hk
  obtain ⟨y,hy⟩ := W.nonempty
  let slide (w : Points n × Points m) : Points n × Points m :=
    (Multi.shift (w.1 k - x k) w.1, Multi.shift (Corr.rt (w.1 k - x k)) w.2)
  have hc : Continuous slide := by
    refine Continuous.prodMk ?_ ?_
    · apply continuous_pi
      intro i
      simp only [Multi.shift]
      fun_prop
    · apply continuous_pi
      intro i
      simp only [Multi.shift,Corr.rt]
      fun_prop
  have hf : slide (x,y) = (x,y) := by
    apply Prod.ext <;> funext i <;> simp [slide,Multi.shift,Corr.rt]
  have hmove : Tendsto (slide ∘ C.reflectJoin.symm) (𝓝 (C.reflectJoin (x,y))) (𝓝 (x,y)) := by
    simpa only [comp_apply,Homeomorph.symm_apply_apply,hf] using!
      (hc.comp C.reflectJoin.symm.continuous).tendsto (C.reflectJoin (x,y))
  apply anchored_germ_injective it iu ht hu (C.reflectJoin_ordered (V.inside hx) (W.inside hy))
  filter_upwards [hmove.eventually ((V.isOpen.prod W.isOpen).eventually_mem
    (show (x,y) ∈ V.region ×ˢ W.region from ⟨hx,hy⟩))] with z hz
  let w := C.reflectJoin.symm z
  have hk : (slide w).1 k = x k := sub_sub_cancel _ _
  have e := eq (slide w).1 (slide w).2 hk hz.1 hz.2
  have eg : gaps unitTime (C.reflectJoin (slide w)) = gaps unitTime z := by
    refine (shifted_join C w.1 w.2 (w.1 k - x k)).trans ?_
    exact congrArg (gaps unitTime) (C.reflectJoin.apply_symm_apply z)
  change anchored T (C.reflectJoin (slide w)) = anchored U (C.reflectJoin (slide w)) at e
  rwa [anchored,anchored,eg] at e

theorem pinned_limit (C : Cut n m l) (V : Window n) (W : Window m)
    (k : Fin n) {x : Points n} (hx : x ∈ V.region) {A : I → Functional l}
    (hb : ∀ f : Fin l → SpaceTest, BoundedAt A (product f))
    (ha : ∀ᶠ i in L, ShiftInvariant (A i) ∧ TailSupport (A i))
    (hi : ShiftInvariant T) (ht : TailSupport T)
    (he : ∀ q : RationalPoints n, pin k (x k) (embed q) ∈ V.region →
      ∀ p : RationalPoints m, embed p ∈ W.region →
      let F := laplaceTest (C.fuse (delta n (pin k (x k) (embed q))) (delta m (embed p)))
      Tendsto (fun i => A i F) L (𝓝 (T F))) :
    ∀ F, Tendsto (fun i => A i F) L (𝓝 (T F)) := by
  intro F
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro u hu
  obtain ⟨B,w⟩ := ultralimit u A hb
  have h := ha.filter_mono hu
  have ib := ShiftInvariant.of_limit (h.mono fun _ e => e.1) w
  have tb := TailSupport.of_limit (h.mono fun _ e => e.2) w
  have e : B = T := by
    apply pinned_injective C V W k hx ib hi tb ht
    intro q hq p hp
    exact tendsto_nhds_unique (w _) ((he q hq p hp).mono_left hu)
  rw [← e]
  exact w F

end TensorWightman.QFT.JointVacuum
