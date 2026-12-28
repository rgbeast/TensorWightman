module

public import TensorWightman.ScalarConstraints

@[expose] public section

/-!
# Continuous distributions from finite assignments

A numerical envelope selects a finite list of Schwartz seminorms and an
integer multiplier for each tuple. Only the selected packets in a finite
trial require scalar values. Exact complex linearity and continuity follow
for the common limit.
-/

noncomputable section
open Function Filter Set Topology
open scoped Real ComplexConjugate Classical

namespace TensorWightman.QFT.ComponentData.FiniteTests
open Profile Tube Reconstruction JointVacuum Constraints
open Fields (Index)

variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}

/-- Numerical data at one tuple, independent of the trial. -/
structure Budget where
  weight : ℕ
  orders : Finset (ℕ × ℕ)

def Budget.bound (b : Budget) (f : JointTest n) : ℝ :=
  b.weight * b.orders.sup (schwartzSeminormFamily ℂ (Positions n) ℂ) f

lemma Budget.nonnegative (b : Budget) (f : JointTest n) : 0 ≤ b.bound f :=
  mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)

lemma Budget.continuous (b : Budget) : Continuous (b.bound (n := n)) := by
  refine continuous_const.mul ?_
  suffices ∀ s : Finset (ℕ × ℕ), Continuous (fun f : JointTest n =>
      s.sup (schwartzSeminormFamily ℂ (Positions n) ℂ) f) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp; exact continuous_const
  | @insert i s _ ih =>
    rw [Finset.sup_insert]
    exact ((schwartz_withSeminorms ℂ (Positions n) ℂ).continuous_seminorm i).max ih

theorem Budget.exists_bound (T : Functional n) :
    ∃ b : Budget, ∀ f, ‖T f‖ ≤ b.bound f := by
  let p := (normSeminorm ℂ ℂ).comp T.toLinearMap
  obtain ⟨s,C,_,hc⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℂ (Positions n) ℂ) p T.continuous.norm
  obtain ⟨k,hk⟩ := exists_nat_gt (C : ℝ)
  refine ⟨⟨k,s⟩,fun f => ?_⟩
  have h : ‖T f‖ ≤ (C : ℝ) * s.sup (schwartzSeminormFamily ℂ (Positions n) ℂ) f := hc f
  exact h.trans (mul_le_mul_of_nonneg_right hk.le (apply_nonneg _ _))

abbrev Envelope {Tag : Type} (r : Tag → ℕ) := ∀ {n : ℕ}, (Fin n → Index r) → Budget

def radius (B : Envelope r) (p : TestPacket r) : ℝ := (B p.labels).bound p.test

def Bounded (D : Kernels r) (B : Envelope r) : Prop :=
  ∀ p, ‖packetEval D p‖ ≤ radius B p

theorem envelope (D : Kernels r) : ∃ B : Envelope r, Bounded D B := by
  choose B h using fun n (i : Fin n → Index r) => Budget.exists_bound (D i)
  exact ⟨fun {_} => B _,fun p => h _ _ _⟩

abbrev Test (r : Tag → ℕ) := Clause (TestPacket r)
abbrev Term (r : Tag → ℕ) := Constraints.Expr (TestPacket r)

def value (i : Fin n → Index r) (F : JointTest n) : Term r := .atom ⟨n,i,F⟩

def equals (p q : Term r) : Test r := .zero (.diff p q)

theorem equals_iff (p q : Term r) (a : TestPacket r → ℂ) :
    (equals p q).Holds a ↔ p.eval a = q.eval a := by
  rw [equals,Clause.zero_iff,Expr.eval,sub_eq_zero]

inductive Linear (r : Tag → ℕ) : Test r → Prop where
  | add {n : ℕ} (i : Fin n → Index r) (F G : JointTest n) :
      Linear r (equals (.diff (value i (F+G)) (value i F)) (value i G))
  | smul {n : ℕ} (i : Fin n → Index r) (c : ℂ) (F : JointTest n) :
      Linear r (equals (value i (c • F)) (.mul (.scalar c) (value i F)))

theorem linear_eval (D : Kernels r) : Models (packetEval D) (Linear r) := by
  intro c hc
  cases hc with
  | add i F G =>
    rw [equals_iff]
    change D i (F+G) - D i F = D i G
    rw [map_add,add_sub_cancel_left]
  | smul i c F =>
    rw [equals_iff]
    exact _root_.map_smul (D i) c F

theorem bundle {a : TestPacket r → ℂ} {B : Envelope r}
    (ha : Models a (Linear r)) (hb : ∀ p, ‖a p‖ ≤ radius B p) :
    ∃ D : Kernels r, packetEval D = a := by
  have h (n : ℕ) (i : Fin n → Index r) : ∃ T : Functional n, ∀ F, T F = a ⟨n,i,F⟩ := by
    let T : JointTest n →ₗ[ℂ] ℂ := {
      toFun := fun F => a ⟨n,i,F⟩
      map_add' := by
        intro F G
        have e := (equals_iff _ _ _).mp (ha _ (.add i F G))
        change a ⟨n,i,F+G⟩ - a ⟨n,i,F⟩ = a ⟨n,i,G⟩ at e
        exact (sub_eq_iff_eq_add'.mp e)
      map_smul' := fun c F => (equals_iff _ _ _).mp (ha _ (.smul i c F)) }
    refine ⟨⟨T,?_⟩,fun _ => rfl⟩
    apply continuous_of_continuousAt_zero T
    rw [ContinuousAt,map_zero,Metric.tendsto_nhds]
    intro ε hε
    have ht : Tendsto ((B i).bound (n := n)) (𝓝 0) (𝓝 0) := by
      simpa only [Budget.bound,map_zero,mul_zero] using!
        ((B i).continuous (n := n)).tendsto 0
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with F hF
    rw [dist_zero_right]
    exact (hb ⟨n,i,F⟩).trans_lt hF
  choose D hD using h
  exact ⟨fun {_} => D _,funext fun p => hD _ p.labels p.test⟩

theorem distributions_iff (B : Envelope r) (P : Set (Test r)) :
    Feasible (radius B) (Linear r ∪ P) ↔
      ∃ D : Kernels r, Bounded D B ∧ Models (packetEval D) P := by
  constructor
  · intro h
    obtain ⟨a,hb,ha⟩ := h.realize (fun p => (B p.labels).nonnegative p.test)
    obtain ⟨hl,hp⟩ := models_union.mp ha
    obtain ⟨D,rfl⟩ := bundle hl hb
    exact ⟨D,hb,hp⟩
  rintro ⟨D,hb,hp⟩
  exact (models_union.mpr ⟨linear_eval D,hp⟩).feasible hb

end TensorWightman.QFT.ComponentData.FiniteTests
