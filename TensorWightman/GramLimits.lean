module

public import TensorWightman.LocalLimits

@[expose] public section

/-!
# Weak convergence and finite Euclidean reflection matrices

The analytic input is a fixed Laplace test for every matrix entry.
Each side can have a different arity and a different sample window.
The convergence proof uses only the standalone tensor library.
-/

noncomputable section
open Function Filter Topology Set
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.ComponentData
open Profile Tube Multi Reconstruction JointVacuum EuclideanStates
open Fields (Index Args basis)
open Lists (Cut)

variable {Tag : Type} {r : Tag → ℕ} {A : ℕ → Kernels r} {D B : Kernels r}
    {V : Windows (Index r)} {n d : ℕ}

theorem WightmanAxioms.gram_laplace (h : WightmanAxioms D) (s t : Sample V) :
    (h.sampled V).gram s t =
      laplace D (Wightman.Multiplet.reflected (Cut.atLength s.1 t.1)
        (basis ∘ s.2.1) (basis ∘ t.2.1))
        ((Cut.atLength s.1 t.1).fuse (delta s.1 (embed s.2.2.val))
          (delta t.1 (embed t.2.2.val))) := by
  have h₁ := (V s.2.1).inside s.2.2.property
  have h₂ := (V t.2.1).inside t.2.2.property
  have hw := TensorExample.translations h.words
  rw [h.gram_value,osVector,osVector,configuration,configuration,
    h.fields.os_pack hw _ h₁,h.fields.os_pack hw _ h₂]
  erw [← h.fields.time (Cut.atLength _ _) hw (basis ∘ s.2.1) (basis ∘ t.2.1) h₁ h₂,h.reading]

theorem WeakLimit.laplace_values (w : WeakLimit A atTop D)
    (ha : ∀ k, WightmanAxioms (A k)) (h : WightmanAxioms D)
    (u : Fin n → Args r) (x : Points n) :
    Tendsto (fun k => laplace (A k) u x) atTop (𝓝 (laplace D u x)) := by
  let F := laplaceTest x
  change Tendsto (fun k => (ha k).data.lifted (wickLabels u) F) atTop
    (𝓝 (h.data.lifted (wickLabels u) F))
  refine Slots.limit (fun k => (ha k).data.slots F) (h.data.slots F) (fun i => ?_) _
  simp_rw [Data.lifted_component]
  exact w i F

theorem WeakLimit.gram (w : WeakLimit A atTop D)
    (ha : ∀ k, WightmanAxioms (A k)) (h : WightmanAxioms D) (s t : Sample V) :
    Tendsto (fun k => ((ha k).sampled V).gram s t) atTop (𝓝 ((h.sampled V).gram s t)) := by
  simp_rw [WightmanAxioms.gram_laplace]
  exact w.laplace_values ha h _ _

def GramConvergence (ha : ∀ k, WightmanAxioms (A k)) (h : WightmanAxioms B)
    (V : Windows (Index r)) (d : ℕ) : Prop :=
  ∀ s t : Sample V, s.1 ≤ d → t.1 ≤ d →
    Tendsto (fun k => ((ha k).sampled V).gram s t) atTop (𝓝 ((h.sampled V).gram s t))

theorem GramConvergence.subsequence {ha : ∀ k, WightmanAxioms (A k)}
    {k : WightmanAxioms B} (hg : GramConvergence ha k V d)
    {φ : ℕ → ℕ} (hp : Tendsto φ atTop atTop)
    (w : WeakLimit (fun j => A (φ j)) atTop D) (h : WightmanAxioms D) :
    SameThrough D B (2*d) := by
  apply (h.gram_through_iff k V).mp
  intro s t hs ht
  exact tendsto_nhds_unique (w.gram (fun j => ha (φ j)) h s t) ((hg s t hs ht).comp hp)

/-- Weak convergence restricted to the specified orders along a filter. -/
def WeakLimitThrough {I : Type} (A : I → Kernels r) (L : Filter I)
    (B : Kernels r) (d : ℕ) : Prop :=
  ∀ {n : ℕ}, n ≤ d → ∀ (i : Fin n → Index r) (F : JointTest n),
    Tendsto (fun k => A k i F) L (𝓝 (B i F))

/-- The sequential case. -/
def WeakThrough (A : ℕ → Kernels r) (B : Kernels r) (d : ℕ) : Prop :=
  WeakLimitThrough A atTop B d

theorem WeakThrough.gram (w : WeakThrough A B (2*d))
    (ha : ∀ k, WightmanAxioms (A k)) (h : WightmanAxioms B) (V : Windows (Index r)) :
    GramConvergence ha h V d := by
  intro s t hs ht
  simp_rw [WightmanAxioms.gram_laplace]
  have hh : s.1 + t.1 ≤ 2*d := by omega
  suffices ∀ (u : Fin (s.1+t.1) → Args r) (x : Points (s.1+t.1)),
      Tendsto (fun k => laplace (A k) u x) atTop (𝓝 (laplace B u x)) from this _ _
  intro u x
  let F := laplaceTest x
  change Tendsto (fun k => (ha k).data.lifted (wickLabels u) F) atTop
    (𝓝 (h.data.lifted (wickLabels u) F))
  refine Slots.limit (fun k => (ha k).data.slots F) (h.data.slots F) (fun i => ?_) _
  simp_rw [Data.lifted_component]
  exact w hh i F

/-- A common positive gap guarantees admissibility of all weak subsequential limits. -/
theorem gram_convergence_iff [Countable Tag] (hd : DiagonalBounds A)
    {b : ℝ} (hb : 0 < b) (hg : ∀ k, MassBound (A k) b)
    (h : WightmanAxioms B) (V : Windows (Index r)) (d : ℕ) :
    GramConvergence (fun k => (hg k).axioms) h V d ↔ WeakThrough A B (2*d) := by
  refine ⟨fun hl => ?_,fun w => w.gram _ _ _⟩
  have ha : ProductBounds A := hd.products (fun k => (hg k).axioms)
  intro n hn i F
  apply tendsto_of_subseq_tendsto
  intro φ hφ
  obtain ⟨ψ,hψ,D,w⟩ := ProductBounds.compactness (ha.subsequence φ)
  have hw := (w.mass_bound hb (Eventually.of_forall fun k => hg (φ (ψ k)))).axioms
  have eq : SameThrough D B (2*d) := hl.subsequence (φ := φ ∘ ψ) (hφ.comp hψ.tendsto_atTop) w hw
  rw [← eq hn i]
  exact ⟨ψ,w i F⟩

/-- Even without a gap, convergence of the entire matrix to an admissible
target is equivalent to convergence to that target on all joint tests. -/
theorem full_gram_convergence_iff (hd : DiagonalBounds A)
    (ha : ∀ k, WightmanAxioms (A k)) (h : WightmanAxioms B) (V : Windows (Index r)) :
    (∀ s t : Sample V, Tendsto (fun k => ((ha k).sampled V).gram s t) atTop
      (𝓝 ((h.sampled V).gram s t))) ↔ WeakLimit A atTop B := by
  refine ⟨fun hl => ?_,fun w => w.gram ha h⟩
  obtain ⟨D,w,_⟩ := (vacuum_rows_iff ha hd V).mp (fun s => ⟨_,hl (emptySample V) s⟩)
  have hw := w.kinematics (Eventually.of_forall fun k => (ha k).kinematics)
  have he := hw.windows_determine h.kinematics V (fun s => by
    have ht := hl (emptySample V) s
    simp_rw [WightmanAxioms.window_eq] at ht
    exact tendsto_nhds_unique (w.windows s) ht)
  subst D
  intro n i F
  exact w i F

/-- Entrywise convergence without a given target. There exists a gapped
Wightman completion of the finite data. All matching admissible targets
agree to double the order. No equality above that order is asserted. -/
theorem gram_completion [Countable Tag] (hd : DiagonalBounds A)
    {b : ℝ} (hb : 0 < b) (hg : ∀ k, MassBound (A k) b)
    (V : Windows (Index r)) (d : ℕ)
    (he : ∀ s t : Sample V, s.1 ≤ d → t.1 ≤ d →
      ∃ z, Tendsto (fun k => (((hg k).axioms).sampled V).gram s t) atTop (𝓝 z)) :
    ∃ D : Kernels r, MassBound D b ∧ WeakThrough A D (2*d) ∧
      ∀ B : Kernels r, WeakThrough A B (2*d) → SameThrough D B (2*d) := by
  obtain ⟨φ,hφ,D,w,hw,hm⟩ := gapped_subsequence hb hg hd
  have hs : GramConvergence (fun k => (hg k).axioms) hw V d := by
    intro s t h₁ h₂
    obtain ⟨z,hz⟩ := he s t h₁ h₂
    have eq := tendsto_nhds_unique (hz.comp hφ.tendsto_atTop)
      (w.gram (fun k => (hg (φ k)).axioms) hw s t)
    exact eq ▸ hz
  have hl : WeakThrough A D (2*d) := (gram_convergence_iff hd hb hg hw V d).mp hs
  refine ⟨D,hm,hl,fun B g n hn i => ?_⟩
  apply ContinuousLinearMap.ext
  exact fun F => tendsto_nhds_unique (hl hn i F) (g hn i F)

end TensorWightman.QFT.ComponentData
