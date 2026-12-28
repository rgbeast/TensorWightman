module

public import TensorWightman.WindowLimits
public import TensorWightman.KinematicLocal

@[expose] public section

/-!
# Local real-time and reflected convergence criteria

A test region and a lower bound on the bump scale index may be chosen
separately for every ordered tuple. Under the stated bounds, convergence
of just these local samples is equivalent to weak convergence of the
entire sequence and to convergence of a local Euclidean vacuum row.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.ComponentData
open Profile Tube JointVacuum EuclideanStates
open Fields (Index)

variable {Tag : Type} {r : Tag → ℕ} {A : ℕ → Kernels r} {D : Kernels r} {b : ℝ}

def LocalLimits (A : ℕ → Kernels r) : Prop :=
  ∀ {n : ℕ} (i : Fin n → Index r), ∃ (U : Set (Positions n)) (N : ℕ),
    IsOpen U ∧ U.Nonempty ∧
      ∀ F ∈ localTests U N, ∃ z, Tendsto (fun k => A k i F) atTop (𝓝 z)

theorem WeakLimit.local_limits (w : WeakLimit A atTop D) : LocalLimits A :=
  fun i => ⟨univ,0,isOpen_univ,univ_nonempty,fun F _ => ⟨D i F,w i F⟩⟩

theorem local_limits_iff (h : ProductBounds A) (ha : ∀ k, Kinematics (A k)) :
    LocalLimits A ↔ ∃! D : Kernels r, WeakLimit A atTop D := by
  refine ⟨fun hl => h.limit_of_unique ?_,?_⟩
  · intro u v hu hv D B hD hB
    have hd := hD.kinematics (Eventually.of_forall ha)
    have he := hB.kinematics (Eventually.of_forall ha)
    apply (hd.local_iff he).mp
    intro n i
    obtain ⟨U,N,ho,hn,hs⟩ := hl i
    refine ⟨U,N,ho,hn,fun F hf => ?_⟩
    obtain ⟨z,hz⟩ := hs F hf
    exact (tendsto_nhds_unique (hD i F) (hz.mono_left hu)).trans
      (tendsto_nhds_unique (hz.mono_left hv) (hB i F))
  · rintro ⟨D,hD,_⟩
    exact hD.local_limits

theorem local_iff_windows (h : ProductBounds A) (ha : ∀ k, Kinematics (A k))
    (V : Windows (Index r)) : LocalLimits A ↔ WindowLimits A V :=
  (local_limits_iff h ha).trans (window_limits_iff h ha V).symm

theorem local_iff_rows (h : DiagonalBounds A) (ha : ∀ k, WightmanAxioms (A k))
    (V : Windows (Index r)) :
    LocalLimits A ↔ ∀ s : Sample V, ∃ z,
      Tendsto (fun k => ((ha k).sampled V).gram (emptySample V) s) atTop (𝓝 z) :=
  (local_limits_iff (h.products ha) (fun k => (ha k).kinematics)).trans
    (vacuum_rows_iff ha h V).symm

theorem gapped_local_iff (_hb : 0 < b) (hg : ∀ k, MassBound (A k) b)
    (h : DiagonalBounds A) : LocalLimits A ↔ ∃! D : Kernels r, WeakLimit A atTop D :=
  local_limits_iff (h.products (fun k => (hg k).axioms)) (fun k => (hg k).axioms.kinematics)

theorem gapped_local (hb : 0 < b) (hg : ∀ k, MassBound (A k) b)
    (h : DiagonalBounds A) (hl : LocalLimits A) :
    ∃! D : Kernels r, WeakLimit A atTop D ∧ WightmanAxioms D ∧ MassBound D b :=
  gapped_limit hb (Eventually.of_forall hg)
    (product_limits_iff.mpr ((gapped_local_iff hb hg h).mp hl))

theorem local_iff_vacuum_rows (hb : 0 < b) (hg : ∀ k, MassBound (A k) b)
    (h : DiagonalBounds A) (V : Windows (Index r)) :
    LocalLimits A ↔ ∀ s : Sample V, ∃ z,
      Tendsto (fun k => ((hg k).axioms.sampled V).gram (emptySample V) s) atTop (𝓝 z) :=
  (gapped_local_iff hb hg h).trans (vacuum_rows_iff (fun k => (hg k).axioms) h V).symm

end TensorWightman.QFT.ComponentData
