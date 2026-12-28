module

public import TensorWightman.Compactness
public import TensorWightman.LocalExcitation

@[expose] public section

/-!
# Limits from observable estimates

The upper bounds can be taken on the diagonal vacuum norms of
polynomials. One variance bounded away from zero prevents collapse to
a one-dimensional vacuum sector. A positive gap is preserved, as are
local polynomial identities whose vacuum square norms tend to zero.
-/

noncomputable section
open Function Filter Set Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.ComponentData
open Profile Tube JointVacuum Reconstruction
open Fields (Index)
open Corr (SpaceTest)

variable {Tag : Type} {r : Tag → ℕ} {D : Kernels r} {A : ℕ → Kernels r} {b : ℝ}

def DiagonalBounds {I : Type} (A : I → Kernels r) : Prop :=
  ∀ l : ComponentList r, ∃ C : ℝ, ∀ k, (read (A k) (adjointList l ++ l)).re ≤ C

def variance (D : Kernels r) (l : ComponentList r) : ℂ :=
  read D (adjointList l ++ l) - conj (read D l) * read D l

lemma WightmanAxioms.diagonal (h : WightmanAxioms D) (l : ComponentList r) :
    ‖read D l‖^2 ≤ (read D (adjointList l ++ l)).re := by
  let X := OperatorTheory.reconstruct h
  have m : X.Matches D := OperatorTheory.onCore_matches h.represents
  have ht : ‖read D l‖ ≤ ‖X.ket l‖ := by
    rw [← m.values,OperatorTheory.System.expectation]
    exact (norm_inner_le_norm _ _).trans_eq (by rw [X.S.unit,one_mul])
  have he : ⟪X.ket l,X.ket l⟫_ℂ = (↑(‖X.ket l‖^2) : ℂ) := by
    rw [Complex.ofReal_pow,inner_self_eq_norm_sq_to_K]
    rfl
  rw [← m.gram,he,Complex.ofReal_re]
  exact pow_le_pow_left₀ (norm_nonneg _) ht _

lemma read_wordAt {n : ℕ} (i : Fin n → Index r) (f : Fin n → SpaceTest) :
    read D (wordAt i f) = D i (product f) := by
  rw [← elementary_eval,elementary_word]
  rfl

theorem DiagonalBounds.products {I : Type} {A : I → Kernels r}
    (h : DiagonalBounds A) (ha : ∀ k, WightmanAxioms (A k)) :
    ProductBounds A := by
  intro n i f
  obtain ⟨C,hC⟩ := h (wordAt i f)
  refine ⟨Real.sqrt C,fun k => ?_⟩
  have ht := ((ha k).diagonal (wordAt i f)).trans (hC k)
  rw [read_wordAt] at ht
  exact Real.le_sqrt_of_sq_le ht

namespace WeakLimit
variable {I : Type*} {L : Filter I} {B : I → Kernels r} (w : WeakLimit B L D)
include w

theorem variances (l : ComponentList r) :
    Tendsto (fun k => variance (B k) l) L (𝓝 (variance D l)) := by
  have h := w.lists l
  exact (w.lists _).sub (((Complex.continuous_conj.tendsto _).comp h).mul h)

theorem nontrivial [L.NeBot] {c : ℝ} (hc : 0 < c) (l : ComponentList r)
    (hl : ∀ᶠ k in L, c ≤ ‖variance (B k) l‖) : HasExcitation D := by
  have he := le_of_tendsto_of_tendsto tendsto_const_nhds (w.variances l).norm hl
  refine ⟨l,sub_ne_zero.mp ?_⟩
  exact norm_pos_iff.mp (hc.trans_le he)

variable {J : Type} [Fintype J] (p : J → ComponentList r) (c : J → ℂ)

theorem squares :
    Tendsto (fun k => squareNorm (B k) p c) L (𝓝 (squareNorm D p c)) := by
  unfold squareNorm
  exact tendsto_finsetSum _ fun i _ => Tendsto.const_mul _
    (tendsto_finsetSum _ fun j _ => Tendsto.const_mul _ (w.lists _))

theorem identity [L.NeBot] (h : WightmanAxioms D) (hp : ∀ j, Cluster.Compact (p j))
    (hs : Tendsto (fun k => squareNorm (B k) p c) L (𝓝 0)) : Identity D p c :=
  (h.identity_iff hp).mpr (tendsto_nhds_unique (w.squares p c) hs)

end WeakLimit

/-- No candidate limiting family or common Hilbert space occurs among the inputs. -/
theorem gapped_subsequence [Countable Tag] (hb : 0 < b) (hg : ∀ k, MassBound (A k) b)
    (h : DiagonalBounds A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ D : Kernels r,
      WeakLimit (fun k => A (φ k)) atTop D ∧ WightmanAxioms D ∧ MassBound D b := by
  have hA : ProductBounds A := h.products (fun k => (hg k).axioms)
  obtain ⟨φ,hφ,D,w⟩ := ProductBounds.compactness hA
  have he := w.mass_bound hb (Eventually.of_forall fun k => hg (φ k))
  exact ⟨φ,hφ,D,w,he.axioms,he⟩

theorem gapped_nontrivial [Countable Tag] (hb : 0 < b) (hg : ∀ k, MassBound (A k) b)
    (h : DiagonalBounds A) (l : ComponentList r) {c : ℝ} (hc : 0 < c)
    (hl : ∀ᶠ k in atTop, c ≤ ‖variance (A k) l‖) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ D : Kernels r,
      WeakLimit (fun k => A (φ k)) atTop D ∧ WightmanAxioms D ∧ MassBound D b ∧
      ∀ U : Set H4, IsOpen U → U.Nonempty → LocalExcitation D U := by
  obtain ⟨φ,hφ,D,w,hw,he⟩ := gapped_subsequence hb hg h
  have hn := w.nontrivial hc l (hφ.tendsto_atTop.eventually hl)
  exact ⟨φ,hφ,D,w,hw,he,fun _ ho hu => (hw.local_excitation ho hu).mp hn⟩

theorem gapped_limit (hb : 0 < b) (hg : ∀ᶠ k in atTop, MassBound (A k) b)
    (h : ProductLimits A) :
    ∃! D : Kernels r, WeakLimit A atTop D ∧ WightmanAxioms D ∧ MassBound D b := by
  obtain ⟨D,w⟩ := h.exists_limit
  have he := w.mass_bound hb hg
  exact ⟨D,⟨w,he.axioms,he⟩,fun B hB => WeakLimit.unique hB.1 w⟩

end TensorWightman.QFT.ComponentData
