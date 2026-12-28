module

public import TensorWightman.DenseConstraints
public import TensorWightman.KinematicConstraints

@[expose] public section

/-!
# A countable presentation by finite scalar feasibility tests

Every constraint involves finitely many packets. To use only countably
many constraints we compare the mentioned packets with dense tests.
The finite witnesses do not have to be linear functionals.
-/

noncomputable section
open Function Filter Set Topology Sum
open scoped Real ComplexConjugate Classical

namespace TensorWightman.QFT.Constraints

theorem models_range {Y X : Type} (f : Y → Clause X) (a : X → ℂ) :
    Models a (range f) ↔ ∀ y, (f y).Holds a := by
  refine ⟨fun h y => h _ (mem_range_self y),?_⟩
  rintro h _ ⟨y,rfl⟩
  apply h

theorem Models.congr {X : Type} {P : Set (Clause X)} {a d : X → ℂ}
    (h : Models a P) (hd : ∀ c : P, ∀ x ∈ c.val.term.atoms, d x = a x) : Models d P := by
  intro c hc
  rw [Clause.Holds,c.congr (hd ⟨c,hc⟩)]
  exact h c hc

end TensorWightman.QFT.Constraints

namespace TensorWightman.QFT.ComponentData.FiniteTests
open Profile Tube Reconstruction JointVacuum Constraints Testing
open Fields (Index)

variable {Tag : Type} {r : Tag → ℕ} {n : ℕ} {B : Envelope r} {P : Set (Test r)}

abbrev Comparison (r : Tag → ℕ) :=
  Σ n : ℕ, (Fin n → Index r) × ℕ × ℕ × (Unit ⊕ ℕ ⊕ ℚ × ℚ)

def compareTests (B : Envelope r) : Comparison r → Test r
  | ⟨n,i,a,d,inl _⟩ =>
    .disk (.diff (value i (test n a)) (value i (test n d)))
      ((B i).bound (test n a - test n d))
  | ⟨n,i,a,d,inr (inl e)⟩ =>
    .disk (.diff (.diff (value i (test n a)) (value i (test n d))) (value i (test n e)))
      ((B i).bound (test n a - test n d - test n e))
  | ⟨n,i,a,d,inr (inr q)⟩ =>
    .disk (.diff (value i (test n a)) (.mul (.scalar (rationalComplex q)) (value i (test n d))))
      ((B i).bound (test n a - rationalComplex q • test n d))

abbrev Link (P : Set (Test r)) := Σ c : P, ↥(c.val.term.atoms) × ℕ

def link (B : Envelope r) (P : Set (Test r)) (q : Link P) : Test r :=
  let p := q.2.1.val
  .disk (.diff (.atom p) (value p.labels (test p.size q.2.2)))
    ((B p.labels).bound (p.test - test p.size q.2.2))

/-- A countable set for countably many species and a countable list of extra tests. -/
def presentation (B : Envelope r) (P : Set (Test r)) : Set (Test r) :=
  range (compareTests B) ∪ range (link B P) ∪ P

theorem presentation_countable [Countable Tag] (B : Envelope r) (hp : P.Countable) :
    (presentation B P).Countable := by
  let := hp.to_subtype
  exact ((countable_range _).union (countable_range _)).union hp

theorem coherent {a : TestPacket r → ℂ} (hb : ∀ p, ‖a p‖ ≤ radius B p)
    (h : Models a (range (compareTests B))) (i : Fin n → Index r) :
    Coherent n (B i) (fun k => a ⟨n,i,test n k⟩) := by
  have ht := (models_range _ _).mp h
  refine ⟨fun k => hb ⟨n,i,test n k⟩,?_,?_,?_⟩
  · intro j d
    have e := ht ⟨n,i,j,d,inl ()⟩
    rw [compareTests,Clause.disk_iff] at e
    exact e
  · intro j d k
    have e := ht ⟨n,i,j,d,inr (inl k)⟩
    rw [compareTests,Clause.disk_iff] at e
    exact e
  · intro j d c
    have e := ht ⟨n,i,j,d,inr (inr c)⟩
    rw [compareTests,Clause.disk_iff] at e
    exact e

theorem Bounded.presentation {D : Kernels r} (hb : Bounded D B)
    (hp : Models (packetEval D) P) : Models (packetEval D) (presentation B P) := by
  rw [FiniteTests.presentation,models_union,models_union,models_range,models_range]
  have he {m} (i : Fin m → Index r) (f : JointTest m) : ‖D i f‖ ≤ (B i).bound f :=
    hb ⟨m,i,f⟩
  refine ⟨⟨?_,?_⟩,hp⟩
  · rintro ⟨m,i,j,d,_|e|c⟩
    · apply Clause.disk_iff.mpr
      simpa only [map_sub] using! he i (test m j - test m d)
    · apply Clause.disk_iff.mpr
      simpa only [map_sub] using! he i (test m j - test m d - test m e)
    · apply Clause.disk_iff.mpr
      simpa only [map_sub,map_smul,smul_eq_mul] using! he i (test m j - rationalComplex c • test m d)
  · rintro ⟨c,⟨p,hp⟩,j⟩
    apply Clause.disk_iff.mpr
    simpa only [map_sub] using! he p.labels (p.test - test p.size j)

theorem dense_trials_iff (B : Envelope r) (P : Set (Test r)) :
    Feasible (radius B) (presentation B P) ↔
      ∃ D : Kernels r, Bounded D B ∧ Models (packetEval D) P := by
  constructor
  · intro h
    obtain ⟨a,hb,ha⟩ := h.realize (fun p => (B p.labels).nonnegative p.test)
    rw [presentation,models_union,models_union,models_range (link B P)] at ha
    choose D hD using fun n (i : Fin n → Index r) => (coherent hb ha.1.1 i).extend
    refine ⟨fun {_} => D _,fun p => (hD _ p.labels).1 p.test,ha.2.congr ?_⟩
    intro c p hp
    apply (hD p.size p.labels).2 p.test (a p)
    intro j
    have e := ha.1.2 ⟨c,⟨p,hp⟩,j⟩
    simp only [link,Clause.disk_iff] at e
    exact e
  rintro ⟨D,hb,hp⟩
  exact (hb.presentation hp).feasible hb

def Checks (B : Envelope r) (P : Set (Test r)) := presentation B (Laws r ∪ P)

theorem checks_countable [Countable Tag] (B : Envelope r) (hp : P.Countable) :
    (Checks B P).Countable :=
  presentation_countable B ((laws_countable r).union hp)

theorem checks_iff (B : Envelope r) (P : Set (Test r)) :
    Feasible (radius B) (Checks B P) ↔
      ∃ D : Kernels r, Bounded D B ∧ Kinematics D ∧ Models (packetEval D) P := by
  simp only [Checks,dense_trials_iff,models_union,laws_iff]

theorem checks_iff_trials (B : Envelope r) (P : Set (Test r)) :
    Feasible (radius B) (Checks B P) ↔ Trials B P :=
  (checks_iff B P).trans (trials_iff B P).symm

end TensorWightman.QFT.ComponentData.FiniteTests
