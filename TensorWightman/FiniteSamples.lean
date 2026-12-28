module

public import TensorWightman.FiniteIdentities
public import TensorWightman.GramDetermination

@[expose] public section

/-!
# Determination of a finite range of orders

The hypotheses may refer to individual distributions on real local
samples, or to exact rational Euclidean data. Only the specified
orders are compared. Neither condition determines all higher orders
in this theorem.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.ComponentData
open Profile Tube Reconstruction JointVacuum Multi EuclideanStates
open Fields (Index basis)

variable {Tag : Type} {r : Tag → ℕ} {D B : Kernels r} {n d : ℕ}

def LocalThrough (D B : Kernels r) (d : ℕ) : Prop :=
  ∀ {n : ℕ}, n ≤ d → ∀ i : Fin n → Index r, ∃ (U : Set (Positions n)) (N : ℕ),
    IsOpen U ∧ U.Nonempty ∧ ∀ F ∈ localTests U N, D i F = B i F

namespace WightmanAxioms

def SamplesThrough (h : WightmanAxioms D) (k : WightmanAxioms B) (d : ℕ) : Prop :=
  ∀ n, n ≤ d → ∃ V : Set (Points n), IsOpen V ∧ V.Nonempty ∧
    ∀ (i : Fin n → Index r) (q : RationalPoints n), embed q ∈ V → Injective (embed q) →
      h.schwinger (basis ∘ i) (embed q) = k.schwinger (basis ∘ i) (embed q)

variable (h : WightmanAxioms D) (k : WightmanAxioms B)

include h k in
theorem local_through : LocalThrough D B d ↔ SameThrough D B d := by
  constructor
  · intro hs n hn i
    obtain ⟨U,N,hu,he,hl⟩ := hs hn i
    exact (h.local_component k i i hu he).mp hl
  intro hs n hn i
  exact ⟨univ,0,isOpen_univ,univ_nonempty,fun F _ => DFunLike.congr_fun (hs hn i) F⟩

theorem samples_through (hs : h.SamplesThrough k d) : SameThrough D B d := by
  intro n hn i
  obtain ⟨V,hv,he,ha⟩ := hs n hn
  refine h.open_basis k hv he (fun j x hx hi => ?_) i
  obtain ⟨s,ht⟩ := sample_sequence x
  have h₁ := (h.analytic (basis ∘ j) x hi).continuousAt.tendsto.comp ht
  have h₂ := (k.analytic (basis ∘ j) x hi).continuousAt.tendsto.comp ht
  apply tendsto_nhds_unique (h₁.congr' _) h₂
  filter_upwards [ht.eventually (hv.eventually_mem hx),
    ht.eventually (eventually_injective hi)] with l hl hl'
  exact ha j (s l) hl hl'

theorem samples_through_iff : h.SamplesThrough k d ↔ SameThrough D B d := by
  refine ⟨h.samples_through k,fun he n hn => ?_⟩
  refine ⟨chamber n,chamber_open n,chamber_nonempty n,fun i q hq _ => ?_⟩
  rw [h.euclidean_basis i hq,k.euclidean_basis i hq]
  exact congrArg (fun T => _ * euclidean T (embed q)) (he hn i)

end WightmanAxioms
end TensorWightman.QFT.ComponentData
