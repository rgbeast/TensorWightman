module

public import TensorWightman.GrowingOrders
public import TensorWightman.WindowCluster
public import TensorWightman.PacketSystem

@[expose] public section

/-!
# A convergence criterion for growing truncated data

The extra test for a unique vacuum is a large-distance estimate
on the original data. For each sufficiently large displacement
the estimate need only hold frequently in the approximation filter.
No uniform decay rate in the displacement is assumed.
-/

noncomputable section
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.ComponentData
open Profile Tube Multi JointVacuum Reconstruction EuclideanStates
open Fields (Index)

variable {Tag I : Type} {r : Tag → ℕ} {A : I → Kernels r} {D : Kernels r}
    {L : Filter I} {V : Windows (Index r)} {n : ℕ}

def defect (D : Kernels r) (a b : TestPacket r) (k : ℕ) : ℂ :=
  mixed D a (b.move (Testing.steps k)) - conj (D a.labels a.test) * D b.labels b.test

theorem WeakLimit.defect (w : WeakLimit A L D) (a b : TestPacket r) (k : ℕ) :
    Tendsto (fun i => ComponentData.defect (A i) a b k) L (𝓝 (ComponentData.defect D a b k)) :=
  (w _ _).sub (((Complex.continuous_conj.tendsto _).comp (w a.labels a.test)).mul
    (w b.labels b.test))

lemma factorizes_iff_defect (D : Kernels r) (a b : TestPacket r) :
    Factorizes D Testing.steps a b ↔ Tendsto (defect D a b) atTop (𝓝 0) := by
  constructor
  · intro h
    simpa only [defect,sub_self] using!
      (show Tendsto (fun k => mixed D a (b.move (Testing.steps k))) atTop
        (𝓝 (conj (D a.labels a.test) * D b.labels b.test)) from h).sub_const
          (conj (D a.labels a.test) * D b.labels b.test)
  intro h
  simpa only [Factorizes,defect,sub_add_cancel,zero_add] using!
    h.add_const (conj (D a.labels a.test) * D b.labels b.test)

/-- The limits are ordered. The threshold in the approximation
filter may depend on the displacement and on the selected pair. -/
def FrequentCluster (A : I → Kernels r) (L : Filter I) (V : Windows (Index r)) : Prop :=
  ∀ {n : ℕ} (i : Fin n → Index r) (p q : (V i).Nodes) (ε : ℝ), 0 < ε →
    ∀ᶠ k in atTop, ∃ᶠ j in L, ‖defect (A j) ⟨n,i,(V i).test p⟩ ⟨n,i,(V i).test q⟩ k‖ < ε

variable [L.NeBot]

theorem WeakLimit.cluster_iff (w : WeakLimit A L D) (V : Windows (Index r)) :
    FrequentCluster A L V ↔ WindowClusters D V := by
  constructor
  · intro h n i p q
    rw [factorizes_iff_defect,Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h i p q (ε/2) (half_pos hε)] with k hk
    rw [dist_zero_right]
    exact (le_of_tendsto_of_frequently (w.defect _ _ k).norm
      (hk.mono fun _ h => h.le)).trans_lt (half_lt_self hε)
  intro h n i p q ε hε
  have ht := (factorizes_iff_defect D _ _).mp (h i p q)
  filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with k hk
  rw [dist_zero_right] at hk
  exact ((w.defect _ _ k).norm.eventually (gt_mem_nhds hk)).frequently

theorem growing_wightman_iff (ha : Growing A L) (hd : ∀ d, DiagonalTail A L d)
    (V : Windows (Index r)) :
    (EntryLimits A L V Staircase ∧ FrequentCluster A L V) ↔
      ∃! D : Kernels r, WightmanAxioms D ∧ WeakLimit A L D := by
  constructor
  · rintro ⟨he,hc⟩
    obtain ⟨D,⟨hk,w⟩,_⟩ := (growing_iff ha hd V).mp he
    have h := (window_cluster_iff V).mpr ⟨hk,(w.cluster_iff V).mp hc⟩
    exact ⟨D,⟨h,w⟩,fun _ k => WeakLimit.unique k.2 w⟩
  rintro ⟨D,⟨h,w⟩,_⟩
  exact ⟨fun s t hr => ⟨_,w.all_entries V Staircase s t hr⟩,
    (w.cluster_iff V).mpr ((window_cluster_iff V).mp h).2⟩

theorem Growing.reconstruction (ha : Growing A L) (hd : ∀ d, DiagonalTail A L d)
    (he : EntryLimits A L V Staircase) (hc : FrequentCluster A L V) :
    ∃ X : OperatorTheory.System r, WeakLimit A L X.kernels ∧ X.domain = X.borchers ∧
      (∀ (a : TestPacket r) (x : X.domain), X.joint x a.labels a.test ∈ X.domain) ∧
      ∀ Y : OperatorTheory.System r, WeakLimit A L Y.kernels →
        ∃! U : X.E ≃ₗᵢ[ℂ] Y.E, X.Intertwines Y U := by
  obtain ⟨D,⟨h,w⟩,_⟩ := (growing_wightman_iff ha hd V).mp ⟨he,hc⟩
  obtain ⟨X,_,e,hx,hs,_⟩ := OperatorTheory.packet_reconstruction h
  have hw : WeakLimit A L X.kernels := by rw [e]; exact w
  exact ⟨X,hw,hx,hs,fun _ wy => OperatorTheory.System.equivalent.mp (WeakLimit.unique hw wy)⟩

end TensorWightman.QFT.ComponentData
