module

public import TensorWightman.AnalyticTruncation
public import TensorWightman.GrowingOrders

@[expose] public section

/-!
# Convergence of growing holomorphic truncations

At each stage the supplied functions end at a prescribed cutoff.
We retain exactly these functions and put zero at larger orders.
The convergence tests use their values, including the fixed tensor
factors, and one short ray per fixed tuple of components.
-/

noncomputable section
open Set Function Filter Topology
open scoped Real

namespace TensorWightman.QFT.AnalyticData
open Profile Tube JointVacuum EuclideanStates
open Fields (Index)
open ComponentData (Kernels Kinematics Truncated Growing WeakLimit WeakLimitThrough
  Balanced Staircase ProductBoundsThrough)
open Forward (afterFirst Directions)

variable {Tag I : Type} {r : Tag → ℕ} {S : I → Family r} {c : I → ℕ}
    {A : I → Kernels r} {D : Kernels r} {V : Windows (Index r)} {L : Filter I}

def padded (S : I → Family r) (c : I → ℕ) : I → Family r :=
  fun a => truncate (S a) (c a)

def Stages (S : I → Family r) (c : I → ℕ) (V : Windows (Index r)) : Prop :=
  ∀ a, Truncation (S a) V (c a)

def Rays (S : I → Family r) : Prop :=
  ∀ {n : ℕ} (i : Fin n → Index r), ∃ y ∈ Directions (afterFirst n),
    Forward.RayBound (fun a => S a i) y

def Boundaries (S : I → Family r) (A : I → Kernels r) : Prop :=
  ∀ a, Represents (S a) (A a)

theorem Boundaries.unique {B : I → Kernels r} (h : Boundaries S A) (k : Boundaries S B) :
    A = B := funext fun a => Represents.unique (h a) (k a)

theorem Boundaries.bounds (h : Boundaries S A) (hr : Rays S) (d : ℕ) :
    ProductBoundsThrough A d := by
  intro n _ i f
  obtain ⟨y,hy,hb⟩ := hr i
  exact hb.boundaries (fun a => (h a i).extension) hy (product f)

lemma Boundaries.through (h : Boundaries S A) (d : ℕ) (a : I) :
    RepresentsThrough (S a) (A a) d := fun _ => h a

theorem Boundaries.interior (h : Boundaries S A) (hr : Rays S) (w : WeakLimit A L D) (d : ℕ) :
    InteriorLimit S L (canonical D) d :=
  interior_of_weak (h.through d) (h.bounds hr d) (w.through d)

theorem Stages.boundaries (h : Stages S c V) :
    ∃! A : I → Kernels r, Boundaries (padded S c) A := by
  choose B hb using fun a => (regular_iff.mp (h a).controlled).exists
  exact ⟨B,hb,fun _ k => Boundaries.unique k hb⟩

theorem Stages.growing (h : Stages S c V) (hc : Tendsto c L atTop)
    (hb : Boundaries (padded S c) A) : Growing A L := by
  intro d
  filter_upwards [hc.eventually (eventually_ge_atTop d)] with a ha
  exact ((Represents.truncation_iff (hb a) V).mp (h a)).mono ha

theorem SampleLimits.all_orders [L.NeBot] (he : SampleLimits S L V Staircase)
    (h : Boundaries S A) (hr : Rays S) : ∃! D : Kernels r, WeakLimit A L D := by
  have h₁ (d : ℕ) : SampleLimits S L V (Balanced d) := fun s t hst => he s t hst.2
  choose B hb using fun d => ((h₁ d).weak (h.through d) (h.bounds hr d)).exists
  let D : Kernels r := fun {n} => @B n n
  have w : WeakLimit A L D := fun {n} i f => (hb n).2 le_rfl i f
  exact ⟨D,w,fun _ k => WeakLimit.unique k w⟩

theorem Stages.recover [L.NeBot] (h : Stages S c V) (hc : Tendsto c L atTop)
    (hr : Rays (padded S c)) (he : SampleLimits (padded S c) L V Staircase) :
    ∃! D : Kernels r, Kinematics D ∧
      ∃ A : I → Kernels r, Boundaries (padded S c) A ∧ WeakLimit A L D := by
  obtain ⟨B,hb,_⟩ := h.boundaries
  obtain ⟨D,w,_⟩ := he.all_orders hb hr
  refine ⟨D,⟨WeakLimit.growing w (h.growing hc hb),B,hb,w⟩,?_⟩
  rintro U ⟨_,A,ha,u⟩
  have e := ha.unique hb
  subst A
  exact WeakLimit.unique u w

variable {U : ℕ → Family r} {b : ℕ → ℕ} {B : ℕ → Kernels r}

theorem Boundaries.rays (h : Boundaries U B) (w : WeakLimit B atTop D) : Rays U := by
  intro n i
  obtain ⟨y,hy⟩ := Forward.directions_nonempty (afterFirst n)
  refine ⟨y,hy,(Forward.Represents.ray_data (A := fun a => B a i) (fun a => h a i) ?_ hy).bound⟩
  intro f
  obtain ⟨C,hC⟩ := (w i f).norm.bddAbove_range
  exact ⟨C,fun a => hC ⟨a,rfl⟩⟩

theorem Boundaries.samples (h : Boundaries S A) (hr : Rays S) (w : WeakLimit A L D)
    (V : Windows (Index r)) : SampleLimits S L V Staircase := by
  intro s t _
  let d := s.1 + t.1
  exact ⟨_,InteriorLimit.sample (h.interior hr w d) (R := fun n m => n+m ≤ d)
    V (fun _ _ hi => hi) s t le_rfl⟩

theorem Stages.sequence_iff (h : Stages U b V) (hc : Tendsto b atTop atTop) :
    (Rays (padded U b) ∧ SampleLimits (padded U b) atTop V Staircase) ↔
    ∃! D : Kernels r, Kinematics D ∧
      ∃ A : ℕ → Kernels r, Boundaries (padded U b) A ∧ WeakLimit A atTop D := by
  refine ⟨fun ⟨hr,he⟩ => h.recover hc hr he,?_⟩
  rintro ⟨D,⟨_,A,ha,w⟩,_⟩
  exact ⟨ha.rays w,ha.samples (ha.rays w) w V⟩

end TensorWightman.QFT.AnalyticData
