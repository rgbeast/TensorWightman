module

public import TensorWightman.GappedLimits
public import TensorWightman.Ultralimits
public import TensorWightman.GramDetermination

@[expose] public section

/-!
# From a local Euclidean window to weak convergence

Uniform bounds on products give compactness along ultrafilters.
Rational samples in an arbitrary positive ordered window for each
component tuple then fix the limit. The uniqueness step uses the
joint boundary theorem and needs no cluster hypothesis. A common
positive gap additionally gives the full limiting Wightman axioms.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.ComponentData
open Profile Tube Multi JointVacuum EuclideanStates
open Fields (Index basis)

variable {Tag : Type} {r : Tag → ℕ} {A : ℕ → Kernels r} {D B : Kernels r} {n : ℕ}

theorem ProductBounds.unique_limit [Countable Tag] (h : ProductBounds A)
    (hu : ∀ (φ ψ : ℕ → ℕ), Tendsto φ atTop atTop → Tendsto ψ atTop atTop →
      ∀ D B : Kernels r, WeakLimit (fun k => A (φ k)) atTop D →
        WeakLimit (fun k => A (ψ k)) atTop B → @D = @B) :
    ∃! D : Kernels r, WeakLimit A atTop D := by
  obtain ⟨φ,hφ,D,hD⟩ := h.compactness
  have w : WeakLimit A atTop D := by
    intro n i F
    apply tendsto_of_subseq_tendsto
    intro ψ hψ
    obtain ⟨θ,hθ,B,hB⟩ := ProductBounds.compactness (h.subsequence ψ)
    have he := hu φ (ψ ∘ θ) hφ.tendsto_atTop (hψ.comp hθ.tendsto_atTop) D B hD hB
    have eq : @D = @B := he
    rw [eq]
    exact ⟨θ,hB i F⟩
  exact ⟨D,w,fun _ h' => WeakLimit.unique h' w⟩

def windowValue (D : Kernels r) {V : Windows (Index r)} (s : Sample V) :=
  (∏ k, Wightman.Multiplet.phase (s.2.1 k)) * euclidean (D s.2.1) (embed s.2.2.val)

theorem WightmanAxioms.window_eq (h : WightmanAxioms D) (V : Windows (Index r))
    (s : Sample V) :
    (h.sampled V).gram (emptySample V) s = windowValue D s := by
  rw [h.vacuum_row,h.euclidean_basis _ ((V s.2.1).inside s.2.2.property)]
  rfl

theorem Kinematics.windows_determine (h : Kinematics D) (k : Kinematics B)
    (V : Windows (Index r)) (he : ∀ s : Sample V, windowValue D s = windowValue B s) :
    @D = @B := by
  funext n i
  obtain ⟨x,hx⟩ := (V i).nonempty
  apply germ_injective (tails_of_conserved (h.spectrum i)) (tails_of_conserved (k.spectrum i))
    ((V i).inside hx)
  filter_upwards [(V i).isOpen.eventually_mem hx] with y hy
  obtain ⟨q,hq⟩ := sample_sequence y
  have ha := (euclidean_analytic (D i) y ((V i).inside hy)).continuousAt.tendsto.comp hq
  have hb := (euclidean_analytic (B i) y ((V i).inside hy)).continuousAt.tendsto.comp hq
  refine tendsto_nhds_unique (ha.congr' ?_) hb
  filter_upwards [hq.eventually ((V i).isOpen.eventually_mem hy)] with j hj
  exact mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr (fun a _ => Wightman.Multiplet.phase_ne (i a)))
    (he ⟨n,i,q j,hj⟩)

theorem WeakLimit.windows {I : Type} {A : I → Kernels r} {L : Filter I}
    (w : WeakLimit A L D) {V : Windows (Index r)} (s : Sample V) :
    Tendsto (fun k => windowValue (A k) s) L (𝓝 (windowValue D s)) :=
  (w s.2.1 (laplaceTest (delta s.1 (embed s.2.2.val)))).const_mul _

def WindowLimits (A : ℕ → Kernels r) (V : Windows (Index r)) : Prop :=
  ∀ s : Sample V, ∃ z, Tendsto (fun k => windowValue (A k) s) atTop (𝓝 z)

theorem window_limits_iff (h : ProductBounds A)
    (ha : ∀ k, Kinematics (A k)) (V : Windows (Index r)) :
    WindowLimits A V ↔ ∃! D : Kernels r, WeakLimit A atTop D := by
  refine ⟨fun he => h.limit_of_unique ?_,?_⟩
  · intro u v hu hv D B hD hB
    have hd := hD.kinematics (Eventually.of_forall ha)
    apply hd.windows_determine (hB.kinematics (Eventually.of_forall ha)) V
    intro s
    obtain ⟨z,hz⟩ := he s
    exact (tendsto_nhds_unique (hD.windows s) (hz.mono_left hu)).trans
      (tendsto_nhds_unique (hz.mono_left hv) (hB.windows s))
  · rintro ⟨D,hD,_⟩ s
    exact ⟨windowValue D s,hD.windows s⟩

theorem vacuum_rows_iff (ha : ∀ k, WightmanAxioms (A k))
    (h : DiagonalBounds A) (V : Windows (Index r)) :
    (∀ s : Sample V, ∃ z, Tendsto (fun k => ((ha k).sampled V).gram (emptySample V) s)
      atTop (𝓝 z)) ↔ ∃! D : Kernels r, WeakLimit A atTop D := by
  simp_rw [WightmanAxioms.window_eq]
  exact window_limits_iff (h.products ha) (fun k => (ha k).kinematics) V

theorem gapped_windows {b : ℝ} (hb : 0 < b) (hg : ∀ k, MassBound (A k) b)
    (h : DiagonalBounds A) (V : Windows (Index r))
    (hs : ∀ s : Sample V, ∃ z, Tendsto (fun k => ((hg k).axioms.sampled V).gram
      (emptySample V) s) atTop (𝓝 z)) :
    ∃! D : Kernels r, WeakLimit A atTop D ∧ WightmanAxioms D ∧ MassBound D b :=
  gapped_limit hb (Eventually.of_forall hg)
    (product_limits_iff.mpr ((vacuum_rows_iff (fun k => (hg k).axioms) h V).mp hs))

end TensorWightman.QFT.ComponentData
