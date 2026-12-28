module

public import TensorWightman.AnalyticAxioms
public import TensorWightman.AnalyticRecovery

@[expose] public section

/-!
# Finite tests directly on holomorphic functions

Above the specified order we store zeros before testing covariance
and the local jump. Only probes of degree at most half the cutoff
enter positivity. No extension of the truncated positive form occurs.
-/

noncomputable section
open Set Function Filter Topology
open scoped Real

namespace TensorWightman.QFT.AnalyticData
open Profile Tube JointVacuum EuclideanStates Reconstruction
open Fields (Index)
open ComponentData (Kernels LawsThrough Truncated ZeroAbove SelectedSamples
  reflectionEntry ReflectionPositive truncated_iff)
open Forward (afterFirst domain)

variable {Tag : Type} {r : Tag → ℕ} {D : Kernels r} {F : Family r}
    {V : Windows (Index r)} {d n : ℕ}

def truncate (F : Family r) (d : ℕ) : Family r := fun {n} i => if n ≤ d then F i else 0

lemma truncate_low (F : Family r) (hn : n ≤ d) (i : Fin n → Index r) :
    truncate F d i = F i := ite_eq_left hn

lemma truncate_high (F : Family r) (hn : d < n) (i : Fin n → Index r) :
    truncate F d i = 0 := ite_eq_right (not_le.mpr hn)

lemma represents_zero (n : ℕ) : Forward.Represents (afterFirst n) 0 0 := by
  have hs : Forward.Supported (afterFirst n) 0 := fun _ _ _ => rfl
  exact ⟨hs,hs.full_boundary,fun {_} _ => rfl⟩

theorem truncate_represents_iff : Represents (truncate F d) D ↔
    ZeroAbove D d ∧ RepresentsThrough F D d := by
  constructor
  · intro h
    constructor
    · intro n hn i
      have hi : Forward.Represents (afterFirst n) 0 (D i) := by
        simpa only [truncate,ite_eq_right (not_le.mpr hn)] using! h i
      exact hi.boundary.unique (represents_zero n).boundary
    intro n hn i
    simpa only [truncate,ite_eq_left hn] using! h i
  rintro ⟨hz,h⟩ n i
  rcases le_or_gt n d with hn|hn
  · simpa only [truncate,ite_eq_left hn] using! h hn i
  simp only [truncate,ite_eq_right (not_le.mpr hn),hz hn]
  exact represents_zero _

theorem truncate_regular_iff : Regular (truncate F d) ↔
    ∀ {n : ℕ}, n ≤ d → ∀ i : Fin n → Index r, Controlled (F i) := by
  constructor
  · intro h n hn i
    simpa only [truncate,ite_eq_left hn] using! h i
  intro h
  obtain ⟨B,⟨hz,he⟩,_⟩ := regular_through h
  exact Represents.regular (truncate_represents_iff.mpr ⟨hz,he⟩)

lemma extended_laws (h : LawsThrough D d) (hz : ZeroAbove D d) (e : ℕ) : LawsThrough D e := by
  refine ⟨h.normalized,?_,?_,?_⟩
  · intro n _ g i f
    rcases le_or_gt n d with hn|hn
    · exact h.covariance hn g i f
    simp only [hz hn,zero_apply,mul_zero,Finset.sum_const_zero]
  · intro n _ i k f hf hs
    rcases le_or_gt (n+2) d with hn|hn
    · exact h.locality hn i k f hf hs
    rw [hz hn,hz hn]
    rfl
  intro n _ i
  rcases le_or_gt n d with hn|hn
  · exact h.spectrum hn i
  simpa only [hz hn i] using!
    (show Conserved (0 : Functional n) from (represents_zero n).supported.conserved)

def PositiveThrough (F : Family r) (V : Windows (Index r)) (d : ℕ) : Prop :=
  ∀ a, checkProbe (fun s t : SelectedSamples V (· ≤ d/2) => entry F s.val t.val) a

structure Truncation (F : Family r) (V : Windows (Index r)) (d : ℕ) : Prop where
  controlled : Regular (truncate F d)
  normalized : Normalized (truncate F d)
  covariance : Covariant (truncate F d)
  locality : Local (truncate F d)
  positive : PositiveThrough F V d

theorem Represents.finite_positive_iff (h : Represents (truncate F d) D)
    (hl : LawsThrough D d) (V : Windows (Index r)) :
    PositiveThrough F V d ↔ ReflectionPositive D V (· ≤ d/2) := by
  have hz : ZeroAbove D d := (truncate_represents_iff.mp h).1
  have he (s t : SelectedSamples V (· ≤ d/2)) :
      entry F s.val t.val = reflectionEntry D s.val t.val := by
    rw [← Represents.entry_eq h
      (fun {n} => (extended_laws hl hz n).spectral.invariant le_rfl)]
    have hn := Nat.add_le_add s.property t.property
    simp only [entry,truncate,ite_eq_left (show s.val.1 + t.val.1 ≤ d by omega)]
  unfold PositiveThrough ReflectionPositive
  simp_rw [he]
  exact (matrix_countable _).symm

theorem Represents.truncation_iff (h : Represents (truncate F d) D) (V : Windows (Index r)) :
    Truncation F V d ↔ Truncated D d := by
  rw [truncated_iff V]
  constructor
  · intro t
    have hl := (Represents.laws_iff h).mp ⟨t.normalized,t.covariance,t.locality⟩ d
    exact ⟨hl,(Represents.finite_positive_iff h hl V).mp t.positive⟩
  rintro ⟨hl,hp⟩
  obtain ⟨hn,hc,he⟩ := (Represents.laws_iff h).mpr
    (extended_laws hl (truncate_represents_iff.mp h).1)
  exact ⟨Represents.regular h,hn,hc,he,(Represents.finite_positive_iff h hl V).mpr hp⟩

theorem truncation_iff (F : Family r) (V : Windows (Index r)) (d : ℕ) :
    Truncation F V d ↔ ∃! D : Kernels r,
      ZeroAbove D d ∧ RepresentsThrough F D d ∧ Truncated D d := by
  constructor
  · intro h
    obtain ⟨D,hD,hu⟩ := regular_iff.mp h.controlled
    obtain ⟨hz,he⟩ := truncate_represents_iff.mp hD
    exact ⟨D,⟨hz,he,(Represents.truncation_iff hD V).mp h⟩,fun _ k =>
      hu _ (truncate_represents_iff.mpr ⟨k.1,k.2.1⟩)⟩
  rintro ⟨D,⟨hz,he,ht⟩,_⟩
  exact (Represents.truncation_iff (truncate_represents_iff.mpr ⟨hz,he⟩) V).mpr ht

end TensorWightman.QFT.AnalyticData
