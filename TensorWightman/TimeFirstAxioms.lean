module

public import TensorWightman.TimeFirstLorentz
public import TensorWightman.TimeFirstSpectrum

@[expose] public section

/-!
# The time-first scalar Wightman conditions

This independent formulation uses three spatial dimensions. It spells
out the distributional conditions in time-first coordinates, including
the inverse Lorentz matrix, adjacent commutativity on nonzero points,
and the uniform spatial cluster bound. The additional analytic kernel
in a Euclidean reconstruction theorem is not an input to this result.
-/

noncomputable section
open Set Function Matrix Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.Scalar.TimeFirst
open Profile Tube JointVacuum

variable {n m : ℕ} {W : Family}

def LorentzCovariant (W : Family) : Prop :=
  ∀ n (A : Mat), ProperMatrix A → ∀ f g : Test n,
    (∀ x, g x = f (fun i => metricInverse A *ᵥ x i)) → W n f = W n g

theorem lorentz_iff : LorentzCovariant W ↔ Scalar.LorentzInvariant (toLast W) := by
  constructor
  · intro h n L F G he
    obtain ⟨f,rfl⟩ := (transport n).surjective F
    obtain ⟨g,rfl⟩ := (transport n).surjective G
    rw [read,read]
    apply h n _ (matrix_proper L)
    intro x
    obtain ⟨y,rfl⟩ := (chart n).surjective x
    rw [← transport_apply,he,transport_apply]
    exact congrArg f (funext fun i => (matrix_inverse_action L (y i)).symm)
  intro h n A ha f g he
  rw [← read W f,← read W g]
  apply h ha.toProper
  intro x
  rw [transport_apply,he,transport_apply]
  exact congrArg f (funext fun i => (ha.inverse_action (x i)).symm)

def SwapAt (W : Family) (i j : Fin n) : Prop :=
  ∀ f g : Test n, (∀ x, f x ≠ 0 → 0 < square (x i - x j)) →
    (∀ x, g x = f (x ∘ Equiv.swap i j)) → W n f = W n g

def Local (W : Family) : Prop :=
  ∀ n (i : Fin n) (hi : i.val + 1 < n), SwapAt W i ⟨i.val+1,hi⟩

lemma local_indices : Local W ↔ ∀ {n : ℕ} (k : Fin (n+1)), SwapAt W k.castSucc k.succ := by
  constructor
  · intro h n k
    exact h _ k.castSucc (Nat.succ_lt_succ k.isLt)
  intro h n i hi
  match n with
  | 0 => exact Fin.elim0 i
  | 1 => omega
  | n+2 => exact h ⟨i.val,Nat.lt_of_succ_lt_succ hi⟩

lemma separated_iff (k : Fin (n+1)) (f : Test (n+2)) :
    (∀ x, f x ≠ 0 → 0 < square (x k.castSucc - x k.succ)) ↔
    (∀ x, transport (n+2) f x ≠ 0 → x ∈ spacelike k) := by
  have he (x : Positions (n+2)) :
      0 < square (chart _ x k.castSucc - chart _ x k.succ) ↔ x ∈ spacelike k := by
    change 0 < square (front (x k.castSucc) - front (x k.succ)) ↔ _
    rw [← map_sub,square_front,neg_pos]
    rfl
  constructor
  · exact fun h x hx => (he x).mp (h _ hx)
  intro h x
  obtain ⟨y,rfl⟩ := (chart (n+2)).surjective x
  exact fun hy => (he y).mpr (h y hy)

lemma swap_transport (k : Fin (n+1)) (f g : Test (n+2)) :
    (∀ x, g x = f (x ∘ Equiv.swap k.castSucc k.succ)) ↔
      transport _ g = permute (adjacent k) (transport _ f) := by
  constructor
  · intro h
    exact SchwartzMap.ext fun x => h (chart _ x)
  intro h x
  obtain ⟨y,rfl⟩ := (chart (n+2)).surjective x
  exact DFunLike.congr_fun h y

theorem local_iff : Local W ↔ Scalar.AdjacentLocal (toLast W) := by
  rw [local_indices]
  constructor
  · intro h n k F hs
    obtain ⟨f,rfl⟩ := (transport _).surjective F
    obtain ⟨g,hg⟩ := (transport _).surjective (permute (adjacent k) (transport _ f))
    rw [← hg,read,read]
    exact h k f g ((separated_iff k f).mpr hs) ((swap_transport k f g).mpr hg)
  intro h n k f g hs hg
  rw [← read W f,← read W g,(swap_transport k f g).mp hg]
  exact h k _ ((separated_iff k f).mp hs)

def Cluster (W : Family) : Prop :=
  ∀ n m (f : Test n) (g : Test m) (ε : ℝ), 0 < ε → ∃ R : ℝ, 0 < R ∧
    ∀ a : Point, a 0 = 0 → R^2 < spaceSq a →
    ∀ g' : Test m, (∀ x, g' x = g (fun i => x i - a)) →
      ‖W (n+m) (tensorProduct f g') - W n f * W m g‖ < ε

theorem cluster_iff : Cluster W ↔ Scalar.Spatial (toLast W) := by
  constructor
  · intro h n m F G ε hε
    obtain ⟨f,rfl⟩ := (transport _).surjective F
    obtain ⟨g,rfl⟩ := (transport _).surjective G
    obtain ⟨R,hr,hc⟩ := h n m f g ε hε
    refine ⟨R,hr,fun a ha hR => ?_⟩
    obtain ⟨g',hg'⟩ := (transport _).surjective (translate _ a (transport _ g))
    rw [← hg',← transport_tensor,read,read,read]
    exact hc (front a) ha ((space_large hr a).mpr hR) g' ((translate_iff a g g').mpr hg')
  intro h n m f g ε hε
  obtain ⟨R,hr,hc⟩ := h (transport _ f) (transport _ g) ε hε
  refine ⟨R,hr,fun a ha hR g' hg' => ?_⟩
  obtain ⟨b,rfl⟩ := front.surjective a
  rw [← read W (tensorProduct f g'),transport_tensor,(translate_iff b g g').mp hg',
    ← read W f,← read W g]
  exact hc b ha ((space_large hr b).mp hR)

structure Axioms (W : Family) : Prop where
  normalized : Normalized W
  translation_invariant : TranslationInvariant W
  lorentz_covariant : LorentzCovariant W
  spectral_support : SpectralCondition W
  locally_commutative : Local W
  positive_definite : Positive W
  hermitian : Hermitian W
  cluster : Cluster W

theorem distributional_iff (W : Family) : Axioms W ↔ Scalar.Distributional (toLast W) := by
  constructor
  · intro h
    exact ⟨normalized_iff.mp h.normalized,positive_iff.mp h.positive_definite,
      hermitian_iff.mp h.hermitian,lorentz_iff.mp h.lorentz_covariant,
      local_iff.mp h.locally_commutative,spectrum_iff.mp h.spectral_support,
      cluster_iff.mp h.cluster⟩
  intro h
  exact ⟨normalized_iff.mpr h.normalized,translation_iff.mpr h.spectrum.translations,
    lorentz_iff.mpr h.lorentz,spectrum_iff.mpr h.spectrum,local_iff.mpr h.local_commutativity,
    positive_iff.mpr h.positive,hermitian_iff.mpr h.hermitian,cluster_iff.mpr h.cluster⟩

theorem components_iff (W : Family) :
    Axioms W ↔ ComponentData.WightmanAxioms (components (toLast W)) :=
  (distributional_iff W).trans (Scalar.distributional_components _)

theorem rank_zero_iff (D : ComponentData.Kernels rank) :
    ComponentData.WightmanAxioms D ↔ Axioms (toFirst (forget D)) := by
  rw [components_iff,toLast_toFirst,components_forget]

theorem realization_iff (W : Family) :
    Axioms W ↔ ∃ X : OperatorTheory.System rank, X.Matches (components (toLast W)) :=
  (distributional_iff W).trans (Scalar.distributional_realization _)

end TensorWightman.QFT.Scalar.TimeFirst
