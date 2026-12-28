module

public import TensorWightman.Compactness

@[expose] public section

/-!
# Simultaneous weak limits along an ultrafilter

Boundedness on each product implies a continuous seminorm bound for
each tuple. The same ultrafilter then gives limits on every test in
every component, even with uncountably many species. This is a compactness
argument for filters and does not assert sequential compactness.
-/

noncomputable section
open Function Filter Set Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Tube JointVacuum
open Fields (Index)
open Corr (SpaceTest)
open Schwartz (BoundedAt)
variable {I : Type} {n : ℕ}

namespace JointVacuum

lemma ultralimit_scalar (u : Ultrafilter I) (f : I → ℂ) {C : ℝ}
    (h : ∀ i, ‖f i‖ ≤ C) : ∃ z, Tendsto f u (𝓝 z) := by
  have hm : Metric.closedBall (0 : ℂ) C ∈ u.map f := by
    apply Ultrafilter.mem_map.mpr
    apply Filter.univ_mem' (f := (u : Filter I))
    intro i
    exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact h i)
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ hm
  exact ⟨z,hz⟩

/-- The limit along every ultrafilter is still tempered. -/
theorem ultralimit (u : Ultrafilter I) (T : I → Functional n)
    (h : ∀ f : Fin n → SpaceTest, BoundedAt T (product f)) :
    ∃ W : Functional n, ∀ F, Tendsto (fun i => T i F) u (𝓝 (W F)) := by
  obtain ⟨p,hp,hb⟩ := Schwartz.test_bound T (product_bound T h)
  choose w hw using fun F => ultralimit_scalar u (fun i => T i F) (hb F)
  have he : Tendsto (fun i x => T i x) u (𝓝 w) := tendsto_pi_nhds.mpr hw
  let D : JointTest n →ₗ[ℂ] ℂ :=
    linearMapOfTendsto w (fun i => (T i).toLinearMap) he
  refine ⟨⟨D,?_⟩,hw⟩
  apply continuous_of_continuousAt_zero D
  rw [ContinuousAt,map_zero,Metric.tendsto_nhds]
  intro ε hε
  have ht : Tendsto p (𝓝 0) (𝓝 0) := by simpa using! hp.tendsto 0
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with F hF
  rw [dist_zero_right]
  exact lt_of_le_of_lt (le_of_tendsto (hw F).norm (Eventually.of_forall (hb F))) hF

end JointVacuum

namespace ComponentData

variable {Tag : Type} {r : Tag → ℕ} {A : I → Kernels r} {D B : Kernels r} {L : Filter I}

theorem ProductBounds.ultralimit (h : ProductBounds A) (u : Ultrafilter I) :
    ∃ D : Kernels r, WeakLimit A u D := by
  choose W hW using fun (n : ℕ) (i : Fin n → Index r) =>
    JointVacuum.ultralimit u (fun t => A t i) (h i)
  exact ⟨fun {_} i => W _ i,fun i => hW _ i⟩

theorem ProductBounds.cluster_point (h : ProductBounds A) (L : Filter I) [L.NeBot] :
    ∃ (u : Ultrafilter I) (D : Kernels r), ↑u ≤ L ∧ WeakLimit A u D := by
  obtain ⟨u,hu⟩ := Ultrafilter.exists_le L
  obtain ⟨D,hw⟩ := h.ultralimit u
  exact ⟨u,D,hu,hw⟩

theorem ProductBounds.unique_cluster (h : ProductBounds A)
    (he : ∀ u : Ultrafilter I, ↑u ≤ L → ∀ D : Kernels r, WeakLimit A u D → @D = @B) :
    WeakLimit A L B := by
  intro n i F
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro u hu
  obtain ⟨D,hw⟩ := h.ultralimit u
  have eq : @D = @B := he u hu D hw
  subst D
  exact hw i F

theorem ProductBounds.limit_of_unique [L.NeBot] (h : ProductBounds A)
    (he : ∀ (u v : Ultrafilter I), ↑u ≤ L → ↑v ≤ L →
      ∀ D B : Kernels r, WeakLimit A u D → WeakLimit A v B → @D = @B) :
    ∃! D : Kernels r, WeakLimit A L D := by
  obtain ⟨v,B,hv,w⟩ := h.cluster_point L
  have hl : WeakLimit A L B :=
    h.unique_cluster (fun u hu D hD => he u v hu hv D B hD w)
  exact ⟨B,hl,fun _ hD => WeakLimit.unique hD hl⟩

end ComponentData
end TensorWightman.QFT
