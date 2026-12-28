module

public import TensorWightman.EuclideanHilbert
public import TensorWightman.Heat

@[expose] public section

/-! Euclidean time and spatial translations of an arbitrary ordered
word are the heat and translation operators of the original system. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Wightman.System
open Corr (SpaceTest fromMom forward)
open Profile Tube
open Modulation (Test)
open SchwartzIntegral (sn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : System d L} {n : ℕ}

open Corr (oneTest down onMom)
def amplitudeHead (W : System d L) (i : Fin (n+1) → L) (y : Points n) :=
  (Null.F d.spectral).amplitude (W.leading i (flip n (euclideanTest y)))

theorem head_formula (hw : W.Fixed) (i : Fin (n+1) → L)
    {x : Four} {y : Points n} (hx : 0 < x.1) (hy : y ∈ positive n) :
    let F := Null.F d.spectral
    ∀ᵐ z ∂F.measure, F.ψ (W.point i (prepend x y)) z =
      Complex.exp (Cone.exponent 1 (Pair.single x) (down (F.momentum z))) *
        W.amplitudeHead i y z := by
  let F := Null.F d.spectral
  have hv := F.value d.spectral.coefficients d.spectral.positive
    (leading_law hw i (flip n (euclideanTest y))) (onMom (oneTest x))
  rw [factor hw i (positive_prepend hx hy),prepend,Fin.cons_zero,Fin.tail_cons]
  filter_upwards [hv,F.supported closed_cone.measurableSet d.spectral.positive] with z h hp
  rw [h,Corr.onMom_apply,Corr.one_value hx hp]
  rfl

lemma delta (x p : Four) (s : ℝ) (b : Space3) :
    Cone.exponent 1 (Pair.single (x+(s,b))) (down p) =
      ↑(-(s*p.1)) + (↑(mink (0,b) p) * Complex.I +
        Cone.exponent 1 (Pair.single x) (down p)) := by
  apply Complex.ext
  · simp [Cone.exponent_re,Cone.temporal,Pair.single,Corr.down_apply]
    ring
  · simp [Cone.exponent_im,Cone.positional,Pair.single,Corr.down_apply,mink,Pairing.dot]
    ring

/-- The original translations and their bounded imaginary time continuation.
Only the first gap is moved. -/
theorem shift (hw : W.Fixed) (i : Fin (n+1) → L)
    {x : Four} {y : Points n} (hx : 0 < x.1) (hy : y ∈ positive n)
    {s : ℝ} (hs : 0 ≤ s) (b : Space3) :
    W.point i (prepend (x + (s,b)) y) =
      d.heat s (d.spectral.A.T (0,b) (W.point i (prepend x y))) := by
  let F := Null.F d.spectral
  have hx' : 0 < (x+(s,b)).1 := add_pos_of_pos_of_nonneg hx hs
  apply F.equal
  filter_upwards [head_formula hw i hx hy, head_formula hw i hx' hy,
    F.translate d.spectral.coefficients (0,b) (W.point i (prepend x y)),
    d.heat_eval s
      (d.spectral.A.T (0,b) (W.point i (prepend x y))),
    F.supported closed_cone.measurableSet d.spectral.positive] with z h h' hv ht hp
  have hz : 0 ≤ F.energy z := hp.1
  rw [h',delta,Complex.exp_add,Complex.exp_add]
  refine Eq.trans ?_ ht.symm
  unfold Last.Data.diagonal
  rw [hv,h,Last.Data.damping,max_eq_left hs,max_eq_right hz,Complex.ofReal_exp]
  simp only [character,mul_assoc]
  rfl

end TensorWightman.QFT.Wightman.System

namespace TensorWightman.QFT.Multi
open Profile Tube

variable {n : ℕ} {Tag : Type} {r : Tag → ℕ} {F G : Config r}

lemma translate_add (v : Four) (F G : Config r) :
    translate v (F+G) = translate v F + translate v G := change_add _ _ _ _

lemma translate_translate (v w : Four) (F : Config r) :
    translate v (translate w F) = translate (w+v) F := by
  simp [translate,change_comp,Function.comp_def,add_assoc]

lemma translate_zero (F : Config r) : translate 0 F = F := by
  rw [translate,change,show Prod.map (id : Fields.Args r → _) (fun x : Four => x+0) = id by
    funext p; simp only [add_zero]; rfl,Multiset.map_id]

lemma Upper.translate (h : Upper F) {v : Four} (hv : 0 ≤ v.1) : Upper (Multi.translate v F) := by
  refine ⟨h.1.translate _,fun z hz => ?_⟩
  obtain ⟨e,he,rfl⟩ := mem_change.mp hz
  exact add_pos_of_pos_of_nonneg (h.2 _ he) hv

lemma positive_delta_shift {x : Points n} (hx : delta n x ∈ positive n) {v : Four} (hv : 0 ≤ v.1) :
    delta n (fun i => x i + v) ∈ positive n := by
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n =>
    rw [delta_first,gaps_shift]
    apply (gaps_positive (a := x 0 + v) (add_pos_of_pos_of_nonneg (full_pos hx 0) hv)).mpr
    exact jump_ordered hx

end TensorWightman.QFT.Multi

namespace TensorWightman.QFT.Wightman.Multiplet
open Profile Tube
open Multi
open Fields (Args turn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ} (M : Wightman.Multiplet W r)

theorem state_shift (hw : W.Fixed) (u : Fin n → Args r) {x : Points n}
    (hx : delta n x ∈ positive n) {s : ℝ} (hs : 0 ≤ s) (b : Space3) :
    M.state u (delta n (fun i => x i + (s,b))) =
    d.heat s (d.spectral.A.T (0,b) (M.state u (delta n x))) := by
  cases n with
  | zero =>
    rw [state,empty_point,empty_point]
    change d.spectral.o.Ω = d.heat s (d.spectral.A.T (0,b) d.spectral.o.Ω)
    rw [d.spectral.invariant]
    exact (d.heat_vacuum _).symm
  | succ n =>
    rw [delta_first] at hx
    have h : (fun j : Fin n => x j.succ - x j.castSucc) ∈ positive n :=
      fun j => by simpa only [gaps_succ] using! hx j.succ
    rw [delta_first,delta_first,gaps_shift,gaps_as,gaps_as]
    exact System.shift hw _ (x := x 0) (by simpa only [gaps_zero] using! hx 0) h hs b

theorem strict_shift (hw : W.Fixed) {F : Config r} {z : E} (h : M.StrictState F z)
    {s : ℝ} (hs : 0 ≤ s) (b : Space3) :
    M.StrictState (Multi.translate (s,b) F) (d.heat s (d.spectral.A.T (0,b) z)) := by
  obtain ⟨n,u,x,rfl,hx,rfl⟩ := h
  rw [Multi.translate,change_pack]
  exact ⟨n,u,fun i => x i + (s,b),rfl,positive_delta_shift hx (v := (s,b)) hs,
    (M.state_shift hw u hx hs b).symm⟩

/-- This moves even words with tied times by the original physical operators. -/
theorem os_shift (hw : W.Fixed) {F : Config r} (h : Upper F)
    {s : ℝ} (hs : 0 ≤ s) (b : Space3) :
    M.os (Multi.translate (s,b) F) = d.heat s (d.spectral.A.T (0,b) (M.os F)) := by
  obtain ⟨z,ha⟩ := M.approximate h
  have ht := ((d.heat s).continuous.tendsto _).comp
    (((d.spectral.A.T (0,b)).continuous.tendsto _).comp (M.os_tends hw h ha))
  refine tendsto_nhds_unique (M.os_tends hw (h.translate (v := (s,b)) hs) ?_) ht
  obtain ⟨n,u,x,X,rfl,hx,hX⟩ := ha
  refine ⟨n,u,fun i => x i + (s,b),fun k i => X k i + (s,b),?_,?_,?_⟩
  · rw [Multi.translate,change_pack]
    rfl
  · exact hx.add (tendsto_const_nhds (x := fun _ => (s,b)))
  filter_upwards [hX] with k hk
  have hy := M.strict_shift hw hk hs b
  rw [Multi.translate,change_pack] at hy
  exact hy

theorem os_time (hw : W.Fixed) {F : Config r} (h : Upper F)
    {s : ℝ} (hs : 0 ≤ s) :
    M.os (Multi.translate (s,0) F) = d.heat s (M.os F) := by
  rw [M.os_shift hw h hs,show ((0,0) : Four) = 0 from rfl,d.spectral.A.at_zero]

theorem os_space (hw : W.Fixed) {F : Config r} (h : Upper F) (b : Space3) :
    M.os (Multi.translate (0,b) F) = d.spectral.A.T (0,b) (M.os F) := by
  rw [M.os_shift hw h le_rfl,d.heat_identity]

end TensorWightman.QFT.Wightman.Multiplet
