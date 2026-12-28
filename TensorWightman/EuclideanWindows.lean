module

public import TensorWightman.EuclideanShift

@[expose] public section

/-!
# Propagation from one window for a fixed component tuple

A closed linear condition on point vectors propagates from the
rational points of any positive-time window to the whole chamber.
A smaller window can be moved into the original window by a strictly
positive rational step. The step may depend on the component tuple.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Tube Multi JointVacuum
open ComponentData (RationalPoints embed)
open Fields (Index basis)

variable {n : ℕ}

namespace EuclideanStates

def advance (s : ℝ) (x : Points n) : Points n := fun i => x i + (s,0)

lemma advance_zero (x : Points n) : advance 0 x = x := by
  funext i
  exact add_zero _

lemma advance_add (s t : ℝ) (x : Points n) :
    advance s (advance t x) = advance (t+s) x := by
  funext i
  simp [advance,add_assoc]

lemma advance_chamber {s : ℝ} (hs : 0 ≤ s) {x : Points n} (hx : x ∈ chamber n) :
    advance s x ∈ chamber n := positive_delta_shift (v := (s,0)) hx hs

lemma advance_embed (s : ℚ) (q : RationalPoints n) :
    ∃ p : RationalPoints n, embed p = advance (s : ℝ) (embed q) := by
  refine ⟨fun i => ((q i).1 + s,(q i).2),?_⟩
  funext i
  simp [embed,advance]

lemma step {A : Set ℝ} (ha : A ∈ 𝓝 0) :
    ∃ s : ℚ, 0 < (s : ℝ) ∧ (s : ℝ) < 1 ∧ (s : ℝ) ∈ A := by
  obtain ⟨a,b,h0,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp ha
  obtain ⟨s,hp,hl⟩ := exists_rat_btwn (lt_min h0.2 zero_lt_one)
  exact ⟨s,hp,(lt_min_iff.mp hl).2,hs ⟨h0.1.trans hp,(lt_min_iff.mp hl).1⟩⟩

theorem Window.inner (V : Window n) :
    ∃ s : ℚ, 0 < (s : ℝ) ∧ (s : ℝ) < 1 ∧ ∃ W : Window n,
      ∀ x ∈ W.region, advance (s : ℝ) x ∈ V.region := by
  obtain ⟨x,hx⟩ := V.nonempty
  have h : Continuous (fun s => advance s x) := by unfold advance; fun_prop
  have hh := h.continuousAt (x := 0)
  obtain ⟨s,hp,hl,he⟩ := step (hh.preimage_mem_nhds
    (V.isOpen.mem_nhds (show advance 0 x ∈ V.region by rwa [advance_zero])))
  have hc : Continuous (@advance n (s : ℝ)) := by unfold advance; fun_prop
  let W : Window n := {
    region := V.region ∩ advance (s : ℝ) ⁻¹' V.region
    isOpen := V.isOpen.inter (V.isOpen.preimage hc)
    inside := fun _ h => V.inside h.1
    nonempty := ⟨x,hx,he⟩ }
  exact ⟨s,hp,hl,W,fun _ hx => hx.2⟩

theorem previous {x : Points n} (hx : x ∈ chamber n) :
    ∃ s : ℝ, 0 < s ∧ ∃ y ∈ chamber n, advance s y = x := by
  have h : Continuous (fun s => advance (-s) x) := by unfold advance; fun_prop
  obtain ⟨s,hp,_,he⟩ := step ((h.continuousAt (x := 0)).preimage_mem_nhds
    ((chamber_open n).mem_nhds (show advance (-0) x ∈ chamber n by rwa [neg_zero,advance_zero])))
  exact ⟨s,hp,advance (-(s : ℝ)) x,he,by rw [advance_add,neg_add_cancel,advance_zero]⟩

end EuclideanStates

open EuclideanStates Wightman

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {Tag : Type} {r : Tag → ℕ}

theorem Wightman.System.rational_closed (hw : W.Fixed) (i : Fin n → L) (V : Window n)
    (P : Submodule ℂ E) (hc : IsClosed (P : Set E))
    (hz : ∀ q : RationalPoints n, embed q ∈ V.region → W.point i (Multi.delta n (embed q)) ∈ P)
    (x : Points n) : W.point i (Multi.delta n x) ∈ P := by
  rw [← hc.submodule_topologicalClosure_eq,← Submodule.orthogonal_orthogonal_eq_closure]
  apply (Submodule.mem_orthogonal _ _).mpr
  intro u hu
  have he := annihilate_rational hw i V u
    (fun q hq => (Submodule.mem_orthogonal' _ _).mp hu _ (hz q hq))
  exact congrArg (fun B : RawTest n →L[ℂ] ℂ =>
    B (Residual.packet (Cone.cone n) (Cone.exponent n (Multi.delta n x)))) he

namespace Wightman.Multiplet
variable (M : Wightman.Multiplet W r)

theorem os_advance (hw : W.Fixed) (i : Fin n → Index r) {x : Points n}
    (hx : x ∈ chamber n) {s : ℝ} (hs : 0 ≤ s) :
    M.os (pack (basis ∘ i) (advance s x)) = d.heat s (M.os (pack (basis ∘ i) x)) := by
  rw [← M.os_time hw (strict_upper _ hx) hs,Multi.translate,change_pack]
  rfl

theorem os_closed (hw : W.Fixed) (i : Fin n → Index r) (V : Window n)
    (P : Submodule ℂ E) (hc : IsClosed (P : Set E))
    (hz : ∀ q : RationalPoints n, embed q ∈ V.region → M.os (pack (basis ∘ i) (embed q)) ∈ P)
    (x : Points n) (hx : x ∈ chamber n) :
    M.os (pack (basis ∘ i) x) ∈ P := by
  rw [M.os_pack hw _ hx]
  apply System.rational_closed hw _ V _ hc _ x
  intro q hq
  have hh := hz q hq
  rw [M.os_pack hw _ (V.inside hq)] at hh
  exact hh

end Wightman.Multiplet
end TensorWightman.QFT
