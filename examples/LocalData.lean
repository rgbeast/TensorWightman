module

public import TensorWightman

/-!
# Using the local data theorems

The wave test may be chosen once, before the label, the Borel set,
and the Euclidean time window. Only the first example tests a single
field. In the second, products at every order are essential.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open TensorWightman TensorWightman.QFT
open Profile Reconstruction ComponentData JointVacuum EuclideanStates
open Fields (Index)
open TensorLabels (component)
open Corr (SpaceTest)

namespace LocalData
variable {S I : Type} {r : S → ℕ} {D : Kernels r} {V X Z U : Set H4}

example (h : WightmanAxioms D) (hu : U ∈ 𝓝 (0 : H4)) :
    ∃ b, Reeh.WaveTest U b ∧
      ∀ (i : Index r) (B : Set H4), MeasurableSet B →
        ∀ V : Set H4, IsOpen V → V.Nonempty → (∀ x ∈ V, ReflectionBump.positive x) →
        (h.reconstruct.data.J.diagonal (h.reconstruct.ket [(component i,b)]) B = 0 ↔
          ∀ g, OneFieldTests.Bump V g → h.reconstruct.data.J.diagonal
            (ReflectedState.vector h.reconstruct (component i) g) B = 0) := by
  obtain ⟨b,hb⟩ := Reeh.wave_test hu
  exact ⟨b,hb,fun i _ hs _ => (h.represents.realizes h).one_field_window hb (component i) hs⟩

example {A : I → Kernels r} {L : Filter I} [L.NeBot]
    {f : SpaceTest} {V : Windows (Index r)}
    (ha : Growing A L) (hb : ∀ d, DiagonalTail A L d)
    (hd : Dense Z) (ho : IsOpen X) (hn : X.Nonempty) (hf : Reeh.WaveTest U f)
    (he : ShapeLimits.Observations A L f X Z) (hc : FrequentCluster A L V) :
    ∃! B : Kernels r, WightmanAxioms B ∧ WeakLimit A L B :=
  (ShapeLimits.reconstruction ha hb hd ho hn
    (fun p hz => (hf.positive p).ne' (congrArg Complex.re hz))).mp ⟨he,hc⟩

/-- Overlap on each mixed word suffices to construct a unique hierarchy. -/
example {A : I → Set S} {F : ∀ i, Kernels (WickOverlap.rank r (A i))}
    (hc : WickOverlap.Covers A) (ha : ∀ i, WightmanAxioms (F i))
    (he : WickOverlap.Compatible A F) :
    ∃! E : Kernels r, WickOverlap.Extends E A F ∧ WightmanAxioms E :=
  (WickOverlap.criterion hc).mp ⟨ha,he⟩

/-- Spectral nullity, including the case of a singleton. -/
example (h : WightmanAxioms D) {B : Set H4} (hs : MeasurableSet B) :
    h.reconstruct.data.J.projection B = 0 ↔
      ∀ A : Finset S,
        (Species.pullback h (Subtype.val : A → S)).reconstruct.data.J.projection B = 0 :=
  Species.null_iff h.represents hs

end LocalData
