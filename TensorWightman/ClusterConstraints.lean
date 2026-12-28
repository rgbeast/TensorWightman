module

public import TensorWightman.CountableConstraints

@[expose] public section

/-!
# Finite scalar tests for existence of Wightman fields

The cluster schedule gives a starting displacement for each precision
and each diagonal bump word. It is common to every finite trial.
-/

noncomputable section
open Function Filter Set Topology
open scoped Real ComplexConjugate Classical

namespace TensorWightman.QFT.ComponentData.FiniteTests
open Profile Tube Reconstruction JointVacuum Constraints Testing
open Fields (Index)

variable {Tag : Type} {r : Tag → ℕ} {D : Kernels r} {P : Set (Test r)}

def word (l : ComponentList r) : Term r := .atom (elementaryPacket l)

lemma eval_word (D : Kernels r) (l : ComponentList r) :
    (word l).eval (packetEval D) = read D l := rfl

def vacuumSquare (l : ComponentList r) : Term r := .mul (.star (word l)) (word l)

def residual (p : ListsOfBumps r) (j : ℕ) : Term r :=
  .diff (word (adjointList (unpack p) ++ shiftWord (steps j) (unpack p))) (vacuumSquare (unpack p))

def tolerance (k : ℕ) : ℝ := 1/((k : ℝ)+1)

lemma tolerance_positive (k : ℕ) : 0 < tolerance k := by unfold tolerance; positivity

lemma tolerance_zero : Tendsto tolerance atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

abbrev Schedule (r : Tag → ℕ) := ListsOfBumps r → ℕ → ℕ

def Clusters (K : Schedule r) : Set (Test r) :=
  range (fun a : ListsOfBumps r × ℕ × ℕ =>
    Clause.disk (residual a.1 (K a.1 a.2.1 + a.2.2)) (tolerance a.2.1))

theorem clusters_countable [Countable Tag] (K : Schedule r) : (Clusters K).Countable := by
  let : Countable (Cluster.samples 0) := Cluster.samples_countable 0
  exact countable_range _

lemma residual_disk (D : Kernels r) (p : ListsOfBumps r) (j k : ℕ) :
    (Clause.disk (residual p j) (tolerance k)).Holds (packetEval D) ↔
      dist (coefficient D (unpack p) (unpack p) (steps j))
        (conj (read D (unpack p)) * read D (unpack p)) ≤ tolerance k := by
  rw [Clause.disk_iff,dist_eq_norm]
  rfl

theorem clusters_iff (D : Kernels r) :
    (∃ K : Schedule r, Models (packetEval D) (Clusters K)) ↔ ∀ p, Testing.diagonal D p := by
  constructor
  · rintro ⟨K,h⟩ p
    have ht := (models_range _ _).mp h
    rw [Testing.diagonal,Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨k,hk⟩ := (tolerance_zero.eventually (gt_mem_nhds hε)).exists
    filter_upwards [eventually_ge_atTop (K p k)] with j hj
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hj
    exact ((residual_disk D p _ k).mp (ht (p,k,m))).trans_lt hk
  intro h
  choose K hK using fun p k => eventually_atTop.1
    (Metric.tendsto_nhds.mp (h p) _ (tolerance_positive k))
  refine ⟨K,(models_range _ _).mpr ?_⟩
  rintro ⟨p,k,m⟩
  exact (residual_disk D p _ k).mpr (hK p k (K p k + m) (Nat.le_add_right _ _)).le

theorem wightman_checks (B : Envelope r) (P : Set (Test r)) :
    (∃ K : Schedule r, Feasible (radius B) (Checks B (Clusters K ∪ P))) ↔
      ∃ D : Kernels r, Bounded D B ∧ WightmanAxioms D ∧ Models (packetEval D) P := by
  constructor
  · rintro ⟨K,h⟩
    obtain ⟨D,hb,hd,hp⟩ := (checks_iff _ _).mp h
    obtain ⟨hc,he⟩ := models_union.mp hp
    have ht := (clusters_iff D).mp ⟨K,hc⟩
    exact ⟨D,hb,(wightman_iff hd.data).mpr
      (axioms_of_diagonal hd.data hd.covariance hd.locality hd.spectrum ht),he⟩
  rintro ⟨D,hb,h,hp⟩
  obtain ⟨K,hK⟩ := (clusters_iff D).mpr (diagonal_of_axioms h.data h.axioms)
  exact ⟨K,(checks_iff _ _).mpr ⟨D,hb,h.kinematics,models_union.mpr ⟨hK,hp⟩⟩⟩

/-- The data consist of polynomial tests on scalar values. -/
def Consistent (P : Set (Test r)) : Prop :=
  ∃ (B : Envelope r) (K : Schedule r), Feasible (radius B) (Checks B (Clusters K ∪ P))

theorem consistent_iff (P : Set (Test r)) :
    Consistent P ↔ ∃ D : Kernels r, WightmanAxioms D ∧ Models (packetEval D) P := by
  constructor
  · rintro ⟨B,h⟩
    obtain ⟨D,_,hd,hp⟩ := (wightman_checks B P).mp h
    exact ⟨D,hd,hp⟩
  rintro ⟨D,hd,hp⟩
  obtain ⟨B,hb⟩ := envelope D
  exact ⟨B,(wightman_checks B P).mpr ⟨D,hb,hd,hp⟩⟩

theorem consistent_system_iff (P : Set (Test r)) :
    Consistent P ↔ ∃ X : OperatorTheory.System r, Models (packetEval X.kernels) P := by
  rw [consistent_iff]
  constructor
  · rintro ⟨D,h,hp⟩
    obtain ⟨X,_,he,_⟩ := OperatorTheory.packet_reconstruction h
    exact ⟨X,by rw [he]; exact hp⟩
  rintro ⟨X,hp⟩
  exact ⟨X.kernels,X.axioms,hp⟩

theorem countable [Countable Tag] (B : Envelope r) (K : Schedule r) (hp : P.Countable) :
    (Checks B (Clusters K ∪ P)).Countable :=
  checks_countable B ((clusters_countable K).union hp)

end TensorWightman.QFT.ComponentData.FiniteTests
