module

public import TensorWightman.ClusterConstraints

@[expose] public section

/-!
# Countable reduction of arbitrary extra packet constraints

The subset chosen here works for all tempered distributions, independently
of their seminorm bounds and cluster schedules. We use the topology of
dense test values together with the discrete choice of a bound at each tuple.
-/

noncomputable section
open Function Set Filter Topology TopologicalSpace
open scoped Real Classical

namespace TensorWightman.QFT.ComponentData.FiniteTests
open Profile Tube Reconstruction JointVacuum Constraints Testing
open Fields (Index)

variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}

namespace Reduction

lemma budget_code : ∃ f : Budget → ℕ, Injective f := by
  obtain ⟨u,hu⟩ := exists_injective_nat (ℕ × Finset (ℕ × ℕ))
  refine ⟨fun b => u (b.weight,b.orders),?_⟩
  rintro ⟨k,s⟩ ⟨m,t⟩ h
  have e : (k,s) = (m,t) := hu h
  cases e
  rfl

structure Point (r : Tag → ℕ) where
  D : Kernels r
  B : Envelope r
  bounded : Bounded D B

def record (x : Point r) (c : Codes r) : ℕ × ℂ :=
  (budget_code.choose (x.B c.2.1),packetEval x.D (decode c))

instance : TopologicalSpace (Point r) :=
  TopologicalSpace.induced record inferInstance

instance [Countable Tag] : SecondCountableTopology (Point r) :=
  secondCountableTopology_induced _ _ record

lemma continuous_record (c : Codes r) : Continuous (fun x : Point r => record x c) :=
  (continuous_apply c).comp (show Continuous (record (r := r)) from continuous_induced_dom)

lemma fixed (x : Point r) (i : Fin n → Index r) : ∀ᶠ y in 𝓝 x, y.B i = x.B i := by
  have h := (continuous_record (r := r) ⟨n,i,0⟩).fst.continuousAt (x := x)
  filter_upwards [h (isOpen_discrete {_} |>.mem_nhds (mem_singleton _))] with y hy
  exact budget_code.choose_spec hy

lemma difference (x : Point r) (i : Fin n → Index r) (F G : JointTest n) :
    dist (x.D i F) (x.D i G) ≤ (x.B i).bound (F-G) := by
  rw [dist_eq_norm,← map_sub]
  exact x.bounded ⟨n,i,F-G⟩

theorem continuous_packet (i : Fin n → Index r) (F : JointTest n) :
    Continuous (fun x : Point r => x.D i F) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨s,hs⟩ := tests_approximate F
  have hh := (tendsto_const_nhds (x := F)).sub hs
  rw [sub_self] at hh
  have ht := ((x.B i).continuous (n := n)).continuousAt.tendsto.comp hh
  rw [Budget.bound_zero] at ht
  obtain ⟨j,hj⟩ := (ht.eventually (gt_mem_nhds (show 0 < ε/3 by linarith))).exists
  let G := test n (s j)
  have hG : (x.B i).bound (F-G) < ε/3 := hj
  have he : Continuous (fun y : Point r => y.D i G) :=
    (continuous_record (r := r) ⟨n,i,s j⟩).snd
  filter_upwards [fixed x i,Metric.tendsto_nhds.mp (he.tendsto x) (ε/3)
    (by linarith)] with y hy hv
  have hx := (difference x i F G).trans_lt hG
  have hd := difference y i F G
  rw [hy] at hd
  rw [dist_comm] at hx
  exact lt_of_le_of_lt (dist_triangle4 (y.D i F) (y.D i G) (x.D i G) (x.D i F))
    (by linarith)

theorem violation_open (c : Test r) :
    IsOpen {x : Point r | 0 < c.error (packetEval x.D)} := by
  have he : Continuous (fun x : Point r => packetEval x.D) :=
    continuous_pi fun p => continuous_packet p.labels p.test
  exact isOpen_lt continuous_const (c.continuous.comp he)

end Reduction

/-- The selection is made before fixing any bounds on the distributions. -/
theorem countable_reduction [Countable Tag] (P : Set (Test r)) :
    ∃ Q ⊆ P, Q.Countable ∧ ∀ D : Kernels r, Models (packetEval D) Q ↔ Models (packetEval D) P := by
  let s := fun c : Test r => {x : Reduction.Point r | 0 < c.error (packetEval x.D)}
  obtain ⟨Q,hQ,hc,he⟩ := isOpen_biUnion_countable P s (fun c _ => Reduction.violation_open c)
  refine ⟨Q,hQ,hc,fun D => ⟨?_,fun h c ha => h c (hQ ha)⟩⟩
  intro h c hp
  obtain ⟨B,hb⟩ := envelope D
  let x : Reduction.Point r := ⟨D,B,hb⟩
  apply le_of_not_gt
  intro hlt
  have hx : x ∈ ⋃ a ∈ P, s a := mem_iUnion₂.mpr ⟨c,hp,hlt⟩
  rw [← he] at hx
  obtain ⟨a,ha,ht⟩ := mem_iUnion₂.mp hx
  exact not_lt_of_ge (h a ha) ht

end TensorWightman.QFT.ComponentData.FiniteTests
