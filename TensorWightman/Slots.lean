module

public import TensorWightman.Restriction

@[expose] public section

/-!
# From joint continuity to separate continuity

A one-slot variation can occur anywhere between fixed spectators.
The Schwartz continuity required on words follows from joint
temperedness and the continuous maps for tensoring with a fixed test.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.JointVacuum
open Profile Tube Wightman Reconstruction
open Corr (SpaceTest)

variable {L : Type} {n : ℕ}

lemma elementary_succ (f : Fin (n+1) → SpaceTest) :
    elementary f = Lists.pack n (Tests.tensor (transform (f 0)) (elementary (Fin.tail f))) := by
  rw [elementary,Lists.simple]
  rfl

lemma elementary_slot (f : Fin n → SpaceTest) (k : Fin n) :
    ∃ T : SpaceTest →L[ℂ] RawTest n, ∀ g, elementary (update f k g) = T g := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) k
    · refine ⟨(Lists.pack n).comp
        ((Tests.tensorLeft (elementary (Fin.tail f))).comp transform),fun g => ?_⟩
      rw [elementary_succ,update_self,Fin.tail_update_zero]
      rfl
    · obtain ⟨T,hT⟩ := ih (Fin.tail f) j
      refine ⟨(Lists.pack n).comp ((Tests.tensorRight (transform (f 0))).comp T),fun g => ?_⟩
      rw [elementary_succ,update_of_ne (Ne.symm j.succ_ne_zero),Fin.tail_update_succ,hT]
      rfl

variable [AddCommGroup L]

/-- The same index controls the varying label and its test. -/
lemma slot_index (l r : Words L) :
    ∃ n, ∃ i : Fin n → L, ∃ f : Fin n → SpaceTest, ∃ k : Fin n, ∀ u g,
      wordAt (update i k u) (update f k g) = l ++ (u,g)::r := by
  induction l with
  | nil =>
    refine ⟨r.length + 1,Fin.cons 0 (fun j => (r.get j).1),
      Fin.cons 0 (fun j => (r.get j).2),0,fun u g => ?_⟩
    rw [Fin.update_cons_zero,Fin.update_cons_zero,wordAt_cons,word_get,List.nil_append]
  | cons a l ih =>
    obtain ⟨n,i,f,k,h⟩ := ih
    refine ⟨n+1,Fin.cons a.1 i,Fin.cons a.2 f,k.succ,fun u g => ?_⟩
    rw [← Fin.cons_update,← Fin.cons_update,wordAt_cons,h,List.cons_append]

variable [Module ℂ L]

/-- Complex multilinearity in the field labels without any topology on `L`. -/
def LabelLinear (K : ∀ {k : ℕ}, (Fin k → L) → RawTest k →L[ℂ] ℂ) : Prop :=
  ∀ {n : ℕ} (i : Fin n → L) (k : Fin n),
    ∃ B : L →ₗ[ℂ] RawTest n →L[ℂ] ℂ, ∀ u, K (update i k u) = B u

theorem word_slots (K : ∀ {k : ℕ}, (Fin k → L) → RawTest k →L[ℂ] ℂ)
    (hk : LabelLinear K) (l r : Words L) :
    ∃ F : L →ₗ[ℂ] SpaceTest →L[ℂ] ℂ, ∀ u g, restrict K (l ++ (u,g)::r) = F u g := by
  obtain ⟨n,i,f,k,hw⟩ := slot_index l r
  obtain ⟨B,hB⟩ := hk i k
  obtain ⟨T,hT⟩ := elementary_slot f k
  let F : L →ₗ[ℂ] SpaceTest →L[ℂ] ℂ := {
    toFun := fun u => (B u).comp T
    map_add' := by
      intro u v
      ext g
      simp
    map_smul' := by
      intro c u
      ext g
      simp }
  refine ⟨F,fun u g => ?_⟩
  rw [← hw,restrict_wordAt,hT]
  exact DFunLike.congr_fun (hB u) (T g)

/-- The algebraic and positivity axioms on joint momentum distributions. -/
structure Family (L : Type) [AddCommGroup L] [Module ℂ L] where
  K : ∀ {n : ℕ}, (Fin n → L) → RawTest n →L[ℂ] ℂ
  A : L →ₛₗ[starRingEnd ℂ] L
  involution : Involutive A
  labels : LabelLinear K
  normalized : K (0 : Fin 0 → L) Lists.one = 1
  positive : KernelPositive (pairing K A)

namespace Family
variable (J : Family L)

lemma normalized_empty : restrict J.K [] = 1 := by
  have h := restrict_wordAt J.K (0 : Fin 0 → L) (0 : Fin 0 → SpaceTest)
  rw [wordAt_zero] at h
  exact h.trans J.normalized

/-- The scalar functional from which the canonical Hilbert space is constructed. -/
def words : Functionals L where
  W := restrict J.K
  A := J.A
  involution := J.involution
  normalized := J.normalized_empty
  positive := positive_words J.K J.A J.positive
  slots := word_slots J.K J.labels

lemma on_product (i : Fin n → L) (f : Fin n → SpaceTest) :
    J.words.W (wordAt i f) = J.K i (elementary f) :=
  restrict_wordAt J.K i f

lemma on_momentum (i : Fin n → L) (f : Fin n → Modulation.Test) :
    J.words.W (wordAt i (System.smear ∘ f)) = J.K i (Lists.simple f) := by
  rw [J.on_product,elementary_smear]

/-- Equality on words recovers the original joint family on every test. -/
theorem recovery {R : Labels L} (h : Conditions J.words R) (i : Fin n → L) :
    kernel h i = J.K i := by
  apply Lists.ext
  intro f
  rw [value,J.on_momentum]

end Family
end TensorWightman.QFT.JointVacuum
