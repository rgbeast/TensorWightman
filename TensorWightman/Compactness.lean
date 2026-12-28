module

public import TensorWightman.SchwartzLimits

@[expose] public section

/-!
# Compactness and convergence of tempered hierarchies

Convergence on every product is enough for a unique weak limit. With
only boundedness on products and countably many species we can choose
a single subsequence for all arities, labels and joint tests.
-/

noncomputable section
open Function Filter Set Topology
open scoped Real

namespace TensorWightman.QFT.ComponentData
open Profile Tube JointVacuum
open Fields (Index)
open Corr (SpaceTest)
open Schwartz (BoundedAt)

variable {Tag : Type} {r : Tag → ℕ} {A : ℕ → Kernels r} {D B : Kernels r}

/-- The bound may depend on all labels and smearing functions. -/
def ProductBounds {I : Type} (A : I → Kernels r) : Prop :=
  ∀ {n : ℕ} (i : Fin n → Index r) (f : Fin n → SpaceTest),
    ∃ C : ℝ, ∀ k, ‖A k i (product f)‖ ≤ C

def ProductLimits (A : ℕ → Kernels r) : Prop :=
  ∀ {n : ℕ} (i : Fin n → Index r) (f : Fin n → SpaceTest),
    ∃ z, Tendsto (fun k => A k i (product f)) atTop (𝓝 z)

theorem WeakLimit.unique {I : Type} {A : I → Kernels r} {L : Filter I} [L.NeBot]
    (h : WeakLimit A L D) (k : WeakLimit A L B) : @D = @B := by
  funext n i
  apply ContinuousLinearMap.ext
  intro F
  exact tendsto_nhds_unique (h i F) (k i F)

theorem ProductLimits.exists_limit (h : ProductLimits A) : ∃ D : Kernels r, WeakLimit A atTop D := by
  choose W hW using fun (n : ℕ) (i : Fin n → Index r) =>
    limit_of_products (fun k => A k i) (h i)
  exact ⟨fun {_} i => W _ i,fun i => hW _ i⟩

theorem product_limits_iff :
    ProductLimits A ↔ ∃! D : Kernels r, WeakLimit A atTop D := by
  constructor
  · intro h
    obtain ⟨D,hD⟩ := h.exists_limit
    exact ⟨D,hD,fun _ hB => WeakLimit.unique hB hD⟩
  rintro ⟨D,hD,_⟩
  exact fun i f => ⟨D i (product f),hD i _⟩

theorem ProductBounds.seminorm {I : Type} {A : I → Kernels r}
    (h : ProductBounds A) {n : ℕ} (i : Fin n → Index r) :
    ∃ p : Seminorm ℂ (JointTest n), Continuous p ∧ ∀ F k, ‖A k i F‖ ≤ p F :=
  Schwartz.test_bound _ (product_bound (fun k => A k i) (h i))

abbrev BumpCode (r : Tag → ℕ) := Σ n : ℕ, (Fin n → Index r) × (Fin n → Cluster.samples 0)

def observation (D : Kernels r) (a : BumpCode r) : ℂ := D a.2.1 (bumps a.1 0 a.2.2)

theorem ProductBounds.limit_of_bumps (h : ProductBounds A)
    (hk : ∀ a, ∃ z, Tendsto (fun k => observation (A k) a) atTop (𝓝 z)) :
    ∃ D : Kernels r, WeakLimit A atTop D := by
  choose W hW using fun (n : ℕ) (i : Fin n → Index r) =>
    limit_of_dense (fun k => A k i) (bumps n 0) (bumps_dense n 0) (h i) (fun q => hk ⟨n,i,q⟩)
  exact ⟨fun {_} i => W _ i,fun i => hW _ i⟩

theorem ProductBounds.subsequence (h : ProductBounds A) (φ : ℕ → ℕ) :
    ProductBounds (fun k => A (φ k)) := by
  intro n i f
  obtain ⟨C,hC⟩ := h i f
  exact ⟨C,fun k => hC (φ k)⟩

theorem ProductBounds.compactness [Countable Tag] (h : ProductBounds A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ D : Kernels r, WeakLimit (fun k => A (φ k)) atTop D := by
  let : Countable (Cluster.samples 0) := Cluster.samples_countable 0
  have hb (a : BumpCode r) : ∃ C : ℝ, ∀ k, ‖observation (A k) a‖ ≤ C :=
    h a.2.1 (fun j => (a.2.2 j).val)
  choose C hC using hb
  let U (a : BumpCode r) := Metric.closedBall (0 : ℂ) (C a)
  have hc : IsCompact (univ.pi U) :=
    isCompact_univ_pi (fun a => isCompact_closedBall _ _)
  have hs (k : ℕ) : observation (A k) ∈ univ.pi U := by
    intro a _
    simp only [U,Metric.mem_closedBall,dist_zero_right]
    exact hC a k
  obtain ⟨z,_,φ,hφ,ht⟩ := hc.tendsto_subseq hs
  refine ⟨φ,hφ,ProductBounds.limit_of_bumps (h.subsequence φ) ?_⟩
  exact fun a => ⟨z a,tendsto_pi_nhds.mp ht a⟩

end TensorWightman.QFT.ComponentData
