module

public import TensorWightman.KinematicGram
public import TensorWightman.Ultralimits

@[expose] public section

/-!
# Weak convergence from finite reflected data

Each entry is the value on a fixed joint Schwartz test up to a nonzero
phase. Uniform bounds on products supply an ultralimit along every
ultrafilter. Translation invariance and the spectral condition identify
the orders covered by the selected cuts. No clustering, mass bound or
countability of the species is assumed.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.ComponentData
open Profile Tube Multi JointVacuum EuclideanStates
open Lists (Cut)
open Fields (Index)

variable {I : Type} {Tag : Type} {r : Tag → ℕ} {A : I → Kernels r}
    {L H : Filter I} {D B : Kernels r} {V : Windows (Index r)}
    {d : ℕ} {R : ℕ → ℕ → Prop}

def EntryLimit (A : I → Kernels r) (L : Filter I) (D : Kernels r)
    (V : Windows (Index r)) (R : ℕ → ℕ → Prop) : Prop :=
  ∀ s t : Sample V, R s.1 t.1 →
    Tendsto (fun i => reflectionEntry (A i) s t) L (𝓝 (reflectionEntry D s t))

def EntryLimits (A : I → Kernels r) (L : Filter I)
    (V : Windows (Index r)) (R : ℕ → ℕ → Prop) : Prop :=
  ∀ s t : Sample V, R s.1 t.1 → ∃ z, Tendsto (fun i => reflectionEntry (A i) s t) L (𝓝 z)

theorem WeakLimit.through (w : WeakLimit A L D) (d : ℕ) :
    WeakLimitThrough A L D d := fun _ i F => w i F

theorem WeakLimitThrough.unique [L.NeBot] (w : WeakLimitThrough A L D d)
    (u : WeakLimitThrough A L B d) : SameThrough D B d := by
  intro n hn i
  exact ContinuousLinearMap.ext (fun F => tendsto_nhds_unique (w hn i F) (u hn i F))

theorem WeakLimitThrough.entries (w : WeakLimitThrough A L D d)
    (V : Windows (Index r)) (hr : ∀ n m, R n m → n + m ≤ d) : EntryLimit A L D V R := by
  intro s t hst
  simp_rw [reflectionEntry_eq]
  exact (w (hr _ _ hst) _ _).const_mul _

theorem WeakLimit.reflection (w : WeakLimit A L D) (s t : Sample V) :
    Tendsto (fun i => reflectionEntry (A i) s t) L (𝓝 (reflectionEntry D s t)) := by
  simp_rw [reflectionEntry_eq]
  exact (w _ _).const_mul _

/-- If the selected scalar limits exist, any full weak limit along a
finer nontrivial filter realizes those values. -/
theorem EntryLimits.realized [H.NeBot] (h : EntryLimits A L V R)
    (hl : H ≤ L) (w : WeakLimit A H D) : EntryLimit A L D V R := by
  intro s t hst
  obtain ⟨z,hz⟩ := h s t hst
  rw [← tendsto_nhds_unique (hz.mono_left hl) (w.reflection s t)]
  exact hz

theorem EntryLimit.identify [H.NeBot] (h : EntryLimit A L B V R)
    (hc : CoversOrders R d) (ha : ∀ᶠ i in L, Kinematics (A i)) (k : Kinematics B)
    (hl : H ≤ L) (w : WeakLimit A H D) : SameThrough D B d :=
  (w.kinematics (ha.filter_mono hl)).determine_entries k hc
    (V := V) fun s t hst =>
      tendsto_nhds_unique (w.reflection s t) ((h s t hst).mono_left hl)

/-- The full family need not have a weak limit at orders above the cut. -/
theorem EntryLimit.weak (h : EntryLimit A L B V R) (hc : CoversOrders R d)
    (hb : ProductBounds A) (ha : ∀ᶠ i in L, Kinematics (A i)) (k : Kinematics B) :
    WeakLimitThrough A L B d := by
  intro n hn i F
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro u hu
  obtain ⟨D,w⟩ := hb.ultralimit u
  have e : SameThrough D B d := h.identify hc ha k hu w
  rw [← e hn i]
  exact w i F

theorem entry_limit_iff (hb : ProductBounds A)
    (ha : ∀ᶠ i in L, Kinematics (A i)) (k : Kinematics B)
    (V : Windows (Index r)) (hc : CoversOrders R d) (hr : ∀ n m, R n m → n + m ≤ d) :
    EntryLimit A L B V R ↔ WeakLimitThrough A L B d :=
  ⟨fun e => e.weak hc hb ha k,fun w => w.entries V hr⟩

theorem balanced_limit_iff (hb : ProductBounds A)
    (ha : ∀ᶠ i in L, Kinematics (A i)) (k : Kinematics B)
    (V : Windows (Index r)) (d : ℕ) :
    EntryLimit A L B V (Balanced d) ↔ WeakLimitThrough A L B d :=
  entry_limit_iff hb ha k V (balanced_covers d) fun _ _ h => h.1

theorem rectangle_limit_iff (hb : ProductBounds A)
    (ha : ∀ᶠ i in L, Kinematics (A i)) (k : Kinematics B)
    (V : Windows (Index r)) (a b : ℕ) :
    EntryLimit A L B V (Rectangle a b) ↔ WeakLimitThrough A L B (a+b) :=
  entry_limit_iff hb ha k V (rectangle_covers a b) fun _ _ h => Nat.add_le_add h.1 h.2

/-- A full kinematic extension exists. Its specified orders are unique.
Clustering of this extension is a separate issue. -/
theorem EntryLimits.completion [L.NeBot] (h : EntryLimits A L V R)
    (hc : CoversOrders R d) (hb : ProductBounds A) (ha : ∀ᶠ i in L, Kinematics (A i)) :
    ∃ (u : Ultrafilter I) (D : Kernels r), ↑u ≤ L ∧ WeakLimit A u D ∧
      Kinematics D ∧ WeakLimitThrough A L D d := by
  obtain ⟨u,D,hu,w⟩ := hb.cluster_point L
  have k := w.kinematics (ha.filter_mono hu)
  exact ⟨u,D,hu,w,k,(h.realized hu w).weak hc hb ha k⟩

theorem entry_limits_iff [L.NeBot] (hb : ProductBounds A) (ha : ∀ᶠ i in L, Kinematics (A i))
    (V : Windows (Index r)) (hc : CoversOrders R d) (hr : ∀ n m, R n m → n + m ≤ d) :
    EntryLimits A L V R ↔ ∃ D : Kernels r, Kinematics D ∧ WeakLimitThrough A L D d := by
  constructor
  · intro h
    obtain ⟨_,D,_,_,k,w⟩ := h.completion hc hb ha
    exact ⟨D,k,w⟩
  rintro ⟨D,_,w⟩ s t hst
  exact ⟨_,w.entries V hr s t hst⟩

end TensorWightman.QFT.ComponentData
