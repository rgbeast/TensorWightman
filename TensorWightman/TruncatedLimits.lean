module

public import TensorWightman.TruncatedBounds

@[expose] public section

/-!
# Truncated weak compactness and closedness

A zero above the cutoff is only a convention for storing finite data.
The weak closure theorem transfers all the finite laws, including
positivity and Hermiticity of the tested matrices.
-/

noncomputable section
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Tube Multi JointVacuum Reconstruction EuclideanStates
open Fields (Index)
open Lists (Cut)

variable {I : Type} {L : Filter I}

theorem Reconstruction.MatrixPositive.limit {X : Type} [L.NeBot]
    {B : I → X → X → ℂ} {K : X → X → ℂ}
    (hb : ∀ᶠ i in L, MatrixPositive (B i))
    (hw : ∀ x y, Tendsto (fun i => B i x y) L (𝓝 (K x y))) : MatrixPositive K := by
  intro α s a c
  let z (U : X → X → ℂ) := ∑ i ∈ s, ∑ j ∈ s, conj (c i) * c j * U (a i) (a j)
  have ht : Tendsto (fun i => z (B i)) L (𝓝 (z K)) :=
    tendsto_finsetSum _ fun _ _ => tendsto_finsetSum _ fun _ _ =>
      Tendsto.const_mul _ (hw _ _)
  have hz : Nonnegative (z K) := by
    apply nonnegative_closed.mem_of_tendsto ht
    filter_upwards [hb] with i h
    obtain ⟨b,hb,he⟩ := h s a c
    rw [show z (B i) = (b:ℂ) from he,Nonnegative,Complex.ofReal_re,Complex.ofReal_im]
    exact ⟨hb,rfl⟩
  exact ⟨_,hz.1,Complex.ext rfl hz.2⟩

namespace ComponentData
variable {Tag : Type} {r : Tag → ℕ} {A : I → Kernels r} {D B : Kernels r} {d : ℕ}

/-- A storage convention. This imposes no condition on a full extension. -/
def ZeroAbove (D : Kernels r) (d : ℕ) : Prop :=
  ∀ {n : ℕ}, d < n → ∀ i : Fin n → Index r, D i = 0

theorem ZeroAbove.unique (h : ZeroAbove D d) (k : ZeroAbove B d) (e : SameThrough D B d) :
    @D = @B := by
  funext n i
  rcases le_or_gt n d with hn|hn
  · exact e hn i
  exact (h hn i).trans (k hn i).symm

theorem ProductBoundsThrough.ultralimit (h : ProductBoundsThrough A d) (u : Ultrafilter I) :
    ∃ D : Kernels r, ZeroAbove D d ∧ WeakLimitThrough A u D d := by
  choose W hW using fun (n : ℕ) (hn : n ≤ d) (i : Fin n → Index r) =>
    JointVacuum.ultralimit u (fun t => A t i) (h hn i)
  let D : Kernels r := fun {n} i => if hn : n ≤ d then W n hn i else 0
  exact ⟨D,fun {n} hn i => by dsimp only [D]; rw [dite_eq_right (not_le.mpr hn)],fun {n} hn i F => by
    dsimp only [D]
    rw [dite_eq_left hn]
    exact hW n hn i F⟩

namespace WeakLimitThrough
variable [L.NeBot] (w : WeakLimitThrough A L D d)
include w

theorem spectral (ha : ∀ᶠ i in L, SpectralThrough (A i) d) : SpectralThrough D d := by
  constructor
  · intro n hn i
    exact ShiftInvariant.of_limit (ha.mono fun _ h => h.invariant hn i) (w hn i)
  intro n hn i F hf hs
  exact tendsto_nhds_unique (w hn i (toPosition n F)) (tendsto_const_nhds.congr'
    (ha.mono fun _ h => (h.spectrum hn i F hf hs).symm))

theorem laws (ha : ∀ᶠ i in L, LawsThrough (A i) d) : LawsThrough D d := by
  refine ⟨?_,?_,?_,(w.spectral (ha.mono fun _ h => h.spectral)).spectrum⟩
  · intro i
    exact tendsto_nhds_unique (w (Nat.zero_le _) i _) (tendsto_const_nhds.congr'
      (ha.mono fun _ h => (h.normalized i).symm))
  · intro n hn g i F
    refine tendsto_nhds_unique (f := fun t => A t i F) ?_ (w hn i F)
    exact (tendsto_finsetSum _ fun b _ => Tendsto.const_mul _
      (w hn (reindex i b) (act n g F))).congr' (ha.mono fun _ h => h.covariance hn g i F)
  intro n hn i k F hf hs
  exact tendsto_nhds_unique (w hn i F)
    ((w hn (i ∘ adjacent k) (permute (adjacent k) F)).congr'
      (ha.mono fun _ h => (h.locality hn i k F hf hs).symm))

theorem positivity {P : ℕ → Prop} (hp : ∀ n m, P n → P m → n+m ≤ d)
    (ha : ∀ᶠ i in L, PositiveOn (A i) P) : PositiveOn D P :=
  MatrixPositive.limit (B := fun i (a b : SelectedPackets r P) => mixed (A i) a.val b.val)
    ha (fun a b => w (hp _ _ a.property b.property) _ _)

theorem truncated (ha : ∀ᶠ i in L, Truncated (A i) d) : Truncated D d :=
  ⟨w.laws (ha.mono fun _ h => h.toLawsThrough),
    w.positivity (fun _ _ _ _ => by omega) (ha.mono fun _ h => h.positivity)⟩

end WeakLimitThrough
end ComponentData
end TensorWightman.QFT
