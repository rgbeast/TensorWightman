module

public import TensorWightman.Ultralimits
public import TensorWightman.CountableMatrices

@[expose] public section

/-!
# Finite scalar systems and compactness

A variable has a prescribed finite radius. Each test is a finite expression
in scalar variables and their complex conjugates. A finite trial assigns
only the variables mentioned in the selected tests. The trials for different
selections or precisions need not agree with one another.
-/

noncomputable section
open Function Filter Set Topology
open scoped Real ComplexConjugate Classical

namespace TensorWightman.QFT.Constraints
open Reconstruction (Nonnegative)

variable {X : Type}

/-- Finite polynomial expressions with complex conjugation. -/
inductive Expr (X : Type) where
  | scalar (c : ℂ)
  | atom (x : X)
  | diff (p q : Expr X)
  | mul (p q : Expr X)
  | star (p : Expr X)
  | total {n : ℕ} (p : Fin n → Expr X)

namespace Expr

def eval (a : X → ℂ) : Expr X → ℂ
  | scalar c => c
  | atom x => a x
  | diff p q => eval a p - eval a q
  | mul p q => eval a p * eval a q
  | star p => conj (eval a p)
  | total p => ∑ i, eval a (p i)

def atoms : Expr X → Finset X
  | scalar _ => ∅
  | atom x => {x}
  | diff p q => atoms p ∪ atoms q
  | mul p q => atoms p ∪ atoms q
  | star p => atoms p
  | total p => Finset.univ.biUnion fun i => atoms (p i)

def sum {I : Type} [Fintype I] (p : I → Expr X) : Expr X :=
  total (fun i => p ((Fintype.equivFin I).symm i))

theorem eval_sum {I : Type} [Fintype I] (a : X → ℂ) (p : I → Expr X) :
    eval a (sum p) = ∑ i, eval a (p i) := by
  rw [sum,eval]
  exact Equiv.sum_comp (Fintype.equivFin I).symm (fun i => eval a (p i))

theorem eval_congr (p : Expr X) {a b : X → ℂ} (h : ∀ x ∈ p.atoms, a x = b x) :
    eval a p = eval b p := by
  induction p with
  | scalar => rfl
  | atom x => exact h x (by simp [atoms])
  | diff p q hp hq =>
    rw [eval,eval,hp (fun x hx => h x (Finset.mem_union_left _ hx)),
      hq (fun x hx => h x (Finset.mem_union_right _ hx))]
  | mul p q hp hq =>
    rw [eval,eval,hp (fun x hx => h x (Finset.mem_union_left _ hx)),
      hq (fun x hx => h x (Finset.mem_union_right _ hx))]
  | star p hp => rw [eval,eval,hp h]
  | total p hp =>
    rw [eval,eval]
    refine Finset.sum_congr rfl fun i hi => hp i (fun x hx => h x ?_)
    exact Finset.mem_biUnion.mpr ⟨i,hi,hx⟩

theorem continuous (p : Expr X) : Continuous (fun a => eval a p) := by
  induction p with
  | scalar => exact continuous_const
  | atom x => exact continuous_apply x
  | diff _ _ hp hq => exact hp.sub hq
  | mul _ _ hp hq => exact hp.mul hq
  | star _ hp => exact Complex.continuous_conj.comp hp
  | total _ hp => exact continuous_finsetSum _ fun i _ => hp i

end Expr

/-- A scalar equality, a nonnegative real value, or a closed disk. -/
inductive Clause (X : Type) where
  | zero (p : Expr X)
  | nonnegative (p : Expr X)
  | disk (p : Expr X) (radius : ℝ)

namespace Clause

def term : Clause X → Expr X
  | zero p | nonnegative p | disk p _ => p

def error (c : Clause X) (a : X → ℂ) : ℝ :=
  match c with
  | zero p => ‖p.eval a‖
  | nonnegative p => max (-(p.eval a).re) |(p.eval a).im|
  | disk p r => ‖p.eval a‖ - r

def Holds (c : Clause X) (a : X → ℂ) : Prop := error c a ≤ 0

variable {p : Expr X} {a : X → ℂ} {d : ℝ}

theorem zero_iff : (zero p).Holds a ↔ p.eval a = 0 := by
  exact norm_le_zero_iff

theorem nonnegative_iff : (nonnegative p).Holds a ↔ Nonnegative (p.eval a) := by
  simp [Holds,error,Nonnegative]

theorem disk_iff : (disk p d).Holds a ↔ ‖p.eval a‖ ≤ d :=
  sub_nonpos

theorem continuous (c : Clause X) : Continuous c.error := by
  cases c with
  | zero p => exact p.continuous.norm
  | nonnegative p =>
    exact (Complex.continuous_re.comp p.continuous).neg.max
      (Complex.continuous_im.comp p.continuous).abs
  | disk p _ => exact p.continuous.norm.sub continuous_const

theorem congr (c : Clause X) {a b : X → ℂ} (h : ∀ x ∈ c.term.atoms, a x = b x) :
    error c a = error c b := by
  have e := Expr.eval_congr c.term h
  cases c <;> simp only [term] at e <;> simp only [error,e]

end Clause

/-- Exact simultaneous satisfaction, with unrestricted ambient dimension. -/
def Models (a : X → ℂ) (P : Set (Clause X)) : Prop := ∀ c ∈ P, c.Holds a

theorem models_union {P Q : Set (Clause X)} {a : X → ℂ} :
    Models a (P ∪ Q) ↔ Models a P ∧ Models a Q :=
  ⟨fun h => ⟨fun c hc => h c (.inl hc),fun c hc => h c (.inr hc)⟩,
    fun h c hc => hc.elim (h.1 c) (h.2 c)⟩

/-- The unknowns in one trial are indexed by this finite set. -/
def unknowns {P : Set (Clause X)} (s : Finset P) : Finset X :=
  s.biUnion fun c => c.val.term.atoms

def fill (s : Finset X) (a : s → ℂ) (x : X) : ℂ := if h : x ∈ s then a ⟨x,h⟩ else 0

def Feasible (B : X → ℝ) (P : Set (Clause X)) : Prop :=
  ∀ s : Finset P, ∀ ε : ℝ, 0 < ε → ∃ a : ↥(unknowns s) → ℂ,
    (∀ x, ‖a x‖ ≤ B x.val) ∧ ∀ c ∈ s, c.val.error (fill _ a) < ε

variable {P : Set (Clause X)} {B : X → ℝ}

theorem Models.feasible {a : X → ℂ} (h : Models a P) (hb : ∀ x, ‖a x‖ ≤ B x) :
    Feasible B P := by
  intro s ε hε
  refine ⟨fun x => a x.val,fun x => hb x.val,fun c hc => ?_⟩
  have e : ∀ x ∈ c.val.term.atoms, fill (unknowns s) (fun y => a y.val) x = a x := by
    intro x hx
    have hm : x ∈ unknowns s := Finset.mem_biUnion.mpr ⟨c,hc,hx⟩
    simp only [fill,dite_eq_left hm]
  rw [c.val.congr e]
  exact lt_of_le_of_lt (h c.val c.property) hε

theorem Feasible.realize (h : Feasible B P) (hb : ∀ x, 0 ≤ B x) :
    ∃ a : X → ℂ, (∀ x, ‖a x‖ ≤ B x) ∧ Models a P := by
  let I := Finset P × ℕ
  choose v hv using fun i : I => h i.1 (1/((i.2 : ℝ)+1)) (by positivity)
  let u : I → X → ℂ := fun i => fill _ (v i)
  have hu (x : X) (i : I) : ‖u i x‖ ≤ B x := by
    simp only [u,fill]
    split_ifs with hx
    · exact (hv i).1 ⟨x,hx⟩
    · rw [norm_zero]
      exact hb x
  obtain ⟨L,hL⟩ := Ultrafilter.exists_le (atTop : Filter I)
  choose a ha using fun x => JointVacuum.ultralimit_scalar L (fun i => u i x) (hu x)
  have hw : Tendsto u L (𝓝 a) := tendsto_pi_nhds.mpr ha
  refine ⟨a,fun x => le_of_tendsto (ha x).norm (Eventually.of_forall (hu x)),?_⟩
  intro c hc
  have hk : Tendsto (fun i : I => i.2) (L : Filter I) atTop := by
    apply tendsto_atTop.2
    intro k
    exact ((eventually_ge_atTop ((∅,k) : I)).mono fun _ h => h.2).filter_mono hL
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hk
  refine le_of_tendsto_of_tendsto (c.continuous.continuousAt.tendsto.comp hw) ht ?_
  let q : P := ⟨c,hc⟩
  filter_upwards [(eventually_ge_atTop (({q},0) : I)).filter_mono hL] with i hi
  exact ((hv i).2 q (hi.1 (Finset.mem_singleton_self _))).le

theorem feasible_iff (hb : ∀ x, 0 ≤ B x) :
    Feasible B P ↔ ∃ a : X → ℂ, (∀ x, ‖a x‖ ≤ B x) ∧ Models a P :=
  ⟨fun h => h.realize hb,fun ⟨_,ha,h⟩ => h.feasible ha⟩

end TensorWightman.QFT.Constraints
