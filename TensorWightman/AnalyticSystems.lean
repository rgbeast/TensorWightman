module

public import TensorWightman.AnalyticStages

@[expose] public section

/-!
# Operator limits from growing holomorphic hierarchies

There are no initial Hilbert spaces. The data consist of functions
on the finite tubes at each stage. After taking a weak limit one
obtains a field theory exactly when the spatial test also holds.
The final unitary comparison uses balanced samples alone.
-/

noncomputable section
open Set Function Filter Topology
open scoped Real ComplexConjugate

namespace TensorWightman.QFT.AnalyticData
open Profile Tube Multi JointVacuum EuclideanStates
open Fields (Index)
open Lists (Cut)
open ComponentData (Kernels Kinematics WightmanAxioms WeakLimit TestPacket
  Staircase Balanced embed window_cluster_iff)
open Forward (afterFirst wick reflectedPoint wick_domain reflected_mem)
open OperatorTheory (System)

variable {Tag I : Type} {r : Tag → ℕ} {S : I → Family r} {c : I → ℕ}
    {A : I → Kernels r} {D : Kernels r} {V : Windows (Index r)}
    {L : Filter I} {F G : Family r} {n : ℕ}

/-- The two approximation and displacement limits have a fixed order. -/
def FrequentSpatial (S : I → Family r) (L : Filter I) (V : Windows (Index r)) : Prop :=
  ∀ {n : ℕ} (i : Fin n → Index r) (p q : (V i).Nodes) (ε : ℝ), 0 < ε →
    ∀ᶠ k in atTop, ∃ᶠ a in L, dist
      (S a ((Cut.atLength n n).join i i)
        (reflectedPoint (Cut.atLength n n) (embed p.val) (spatially (embed q.val) (lattice k))))
      (conj (S a i (wick (embed p.val))) * S a i (wick (embed q.val))) < ε

theorem spatial_limit_iff [L.NeBot] (h : ∀ d, InteriorLimit S L F d) (V : Windows (Index r)) :
    FrequentSpatial S L V ↔ Spatial F V := by
  have he {n : ℕ} (i : Fin n → Index r) (p q : (V i).Nodes) (k : ℕ) :=
    ((h (n+n) le_rfl ((Cut.atLength n n).join i i)).tendsto_at
      (reflected_mem (Cut.atLength n n) ((V i).inside p.property)
        (spatially_mem ((V i).inside q.property) (lattice k)))).dist
      (((Complex.continuous_conj.tendsto _).comp
        ((h n le_rfl i).tendsto_at (wick_domain ((V i).inside p.property) _))).mul
          ((h n le_rfl i).tendsto_at (wick_domain ((V i).inside q.property) _)))
  constructor
  · intro hs n i p q
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hs i p q (ε/2) (half_pos hε)] with k hk
    exact (le_of_tendsto_of_frequently (he i p q k)
      (hk.mono fun _ h => h.le)).trans_lt (half_lt_self hε)
  intro hs n i p q ε hε
  filter_upwards [Metric.tendsto_nhds.mp (hs i p q) ε hε] with k hk
  exact ((he i p q k).eventually (gt_mem_nhds hk)).frequently

theorem Boundaries.wightman_iff [L.NeBot] (h : Boundaries S A) (hr : Rays S)
    (w : WeakLimit A L D) (hk : Kinematics D) (V : Windows (Index r)) :
    WightmanAxioms D ↔ FrequentSpatial S L V := by
  have e := Represents.spatial_iff (canonical_represents hk.spectrum) hk V
  rw [window_cluster_iff V,spatial_limit_iff (h.interior hr w) V,e]
  exact ⟨And.right,fun k => ⟨hk,k⟩⟩

/-- Boundary convergence concerns the sampled kernels of the proposed system. -/
def SystemLimit (S : I → Family r) (L : Filter I) (X : System r) : Prop :=
  ∃ A : I → Kernels r, Boundaries S A ∧ WeakLimit A L X.kernels

theorem SystemLimit.samples {X : System r} (h : SystemLimit S L X)
    (hr : Rays S) (V : Windows (Index r)) :
    SampleLimit S L (canonical X.kernels) V Staircase := by
  obtain ⟨A,ha,w⟩ := h
  intro s t _
  exact InteriorLimit.sample (ha.interior hr w (s.1+t.1))
    (R := fun n m => n + m ≤ s.1 + t.1) V (fun _ _ he => he) s t le_rfl

theorem SampleLimit.unitary [L.NeBot] {X Y : System r}
    (h : SampleLimit S L (canonical X.kernels) V Staircase)
    (k : SampleLimit S L (canonical Y.kernels) V Staircase) :
    ∃! U : X.E ≃ₗᵢ[ℂ] Y.E, X.Intertwines Y U := by
  apply OperatorTheory.System.equivalent.mp
  funext n i
  have he : EqualSamples (canonical X.kernels) (canonical Y.kernels) V (Balanced n) :=
    fun s t hr => tendsto_nhds_unique (h s t hr.2) (k s t hr.2)
  exact (Represents.balanced_iff (canonical_represents X.axioms.spectrum)
    (canonical_represents Y.axioms.spectrum) V n).mp he le_rfl i

theorem Stages.reconstruction [L.NeBot] (h : Stages S c V) (hc : Tendsto c L atTop)
    (hr : Rays (padded S c)) (he : SampleLimits (padded S c) L V Staircase)
    (hs : FrequentSpatial (padded S c) L V) :
    ∃ X : System r, SystemLimit (padded S c) L X ∧ X.domain = X.borchers ∧
      (∀ (a : TestPacket r) (x : X.domain), X.joint x a.labels a.test ∈ X.domain) ∧
      ∀ Y : System r, SampleLimit (padded S c) L (canonical Y.kernels) V Staircase →
        ∃! U : X.E ≃ₗᵢ[ℂ] Y.E, X.Intertwines Y U := by
  obtain ⟨D,⟨hk,A,ha,w⟩,_⟩ := h.recover hc hr he
  obtain ⟨X,_,e,hx,ht,_⟩ := OperatorTheory.packet_reconstruction
    ((ha.wightman_iff hr w hk V).mpr hs)
  have hu : SystemLimit (padded S c) L X := ⟨A,ha,by rw [e]; exact w⟩
  exact ⟨X,hu,hx,ht,fun _ k => (hu.samples hr V).unitary k⟩

theorem Stages.system_iff {U : ℕ → Family r} {b : ℕ → ℕ}
    (h : Stages U b V) (hc : Tendsto b atTop atTop) :
    (Rays (padded U b) ∧ SampleLimits (padded U b) atTop V Staircase ∧
      FrequentSpatial (padded U b) atTop V) ↔
    ∃ X : System r, SystemLimit (padded U b) atTop X := by
  constructor
  · rintro ⟨hr,he,hs⟩
    obtain ⟨X,hx,_⟩ := h.reconstruction hc hr he hs
    exact ⟨X,hx⟩
  rintro ⟨X,A,ha,w⟩
  have hr : Rays (padded U b) := ha.rays w
  exact ⟨hr,ha.samples hr w V,(ha.wightman_iff hr w X.axioms.kinematics V).mp X.axioms⟩

end TensorWightman.QFT.AnalyticData
