module

public import TensorWightman.LocalProducts

@[expose] public section

/-!
# Equivalence of joint and word locality

The reverse direction is a statement on arbitrary joint test functions.
It uses local approximation rather than ordinary Schwartz density.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.JointVacuum
open Profile Tube Wightman Reconstruction
open Corr (SpaceTest)

variable {L X : Type} {n : ℕ}

lemma ofFn_cons (a : X) (v : Fin n → X) :
    List.ofFn (Fin.cons a v : Fin (n+1) → X) = a :: List.ofFn v := by
  rw [List.ofFn_succ]
  simp

lemma split_head (a : Fin (n+2) → X) :
    List.ofFn (a ∘ adjacent 0) = a 1 :: a 0 :: List.ofFn (Fin.tail (Fin.tail a)) := by
  have he : (Fin.cons (a 0) (Fin.cons (a 1) (Fin.tail (Fin.tail a))) : Fin (n+2) → X) = a := by
    have h : (Fin.cons (a 1) (Fin.tail (Fin.tail a)) : Fin (n+1) → X) = Fin.tail a :=
      Fin.cons_self_tail (Fin.tail a)
    rw [h,Fin.cons_self_tail]
  exact (congrArg (fun v => List.ofFn (v ∘ adjacent 0)) he.symm).trans (by
    rw [adjacent_zero,ofFn_cons,ofFn_cons])

lemma split_pair (a : Fin (n+2) → X) (k : Fin (n+1)) :
    ∃ l r, List.ofFn a = l ++ a k.castSucc :: a k.succ :: r ∧
      List.ofFn (a ∘ adjacent k) = l ++ a k.succ :: a k.castSucc :: r := by
  have first {m : ℕ} (b : Fin (m+2) → X) :
      ∃ l r, List.ofFn b = l ++ b (0 : Fin (m+1)).castSucc :: b (0 : Fin (m+1)).succ :: r ∧
      List.ofFn (b ∘ adjacent 0) = l ++ b (0 : Fin (m+1)).succ :: b (0 : Fin (m+1)).castSucc :: r := by
    refine ⟨[],List.ofFn (Fin.tail (Fin.tail b)),?_,split_head b⟩
    rw [List.ofFn_succ,List.ofFn_succ]
    rfl
  induction n with
  | zero =>
    rw [show k = 0 by omega]
    exact first a
  | succ n ih =>
    refine Fin.cases (first a) (fun j => ?_) k
    obtain ⟨l,r,he,he'⟩ := ih (Fin.tail a) j
    refine ⟨a 0 :: l,r,?_,?_⟩
    · rw [List.ofFn_succ,List.cons_append,← Fin.succ_castSucc]
      exact congrArg (List.cons (a 0)) he
    · have e : a ∘ adjacent j.succ =
          Fin.cons (a 0) (Fin.tail a ∘ adjacent j) := by
        rw [← adjacent_succ,Fin.cons_self_tail]
      rw [e,ofFn_cons,he',List.cons_append,← Fin.succ_castSucc]
      rfl

lemma split_label (i : Fin n → L) (f : Fin n → SpaceTest) (k : Fin n) :
    ∃ l r : Words L, ∀ u, wordAt (update i k u) f = l ++ (u,f k) :: r := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) k
    · refine ⟨[],wordAt (Fin.tail i) (Fin.tail f),fun u => ?_⟩
      rw [wordAt_succ,update_self,Fin.tail_update_zero,List.nil_append]
    · obtain ⟨l,r,h⟩ := ih (Fin.tail i) (Fin.tail f) j
      refine ⟨(i 0,f 0) :: l,r,fun u => ?_⟩
      rw [wordAt_succ,Fin.tail_update_succ,update_of_ne (Ne.symm j.succ_ne_zero),h,List.cons_append]
      rfl

variable [AddCommGroup L] [Module ℂ L]

namespace Distributions
variable (S : Distributions L)

lemma local_products (h : S.words.Local) (i : Fin (n+2) → L) (k : Fin (n+1))
    (f : Fin (n+2) → SpaceTest) (hf : HasCompactSupport ⇑(f k.castSucc))
    (hg : HasCompactSupport ⇑(f k.succ)) (hs : Separate (f k.castSucc) (f k.succ)) :
    S.D i (product f) = S.D (i ∘ adjacent k) (permute (adjacent k) (product f)) := by
  rw [permute_product,← S.on_product,← S.on_product]
  let a := fun j => (i j,f j)
  change S.words.W (List.ofFn a) = S.words.W (List.ofFn (a ∘ adjacent k))
  obtain ⟨l,r,he,he'⟩ := split_pair a k
  rw [he,he']
  exact h _ _ _ _ hf hg hs l r

theorem local_iff : S.Local ↔ S.words.Local := by
  refine ⟨S.local_words,fun h n i k F hf => ?_⟩
  let T := S.D i - (S.D (i ∘ adjacent k)).comp (permute (adjacent k))
  have ht : T F = 0 := by
    apply local_ext k T _ F hf
    intro f ha hb hs
    exact sub_eq_zero.mpr (S.local_products h i k f ha hb hs)
  exact sub_eq_zero.mp ht

theorem covariant_iff (R : Labels L) : S.Covariant R ↔ S.words.Covariant R := by
  refine ⟨S.covariant_words,fun h => ⟨h.adjoint,?_⟩⟩
  intro n g i F
  have he : (S.D (R.onLabel g ∘ i)).comp (act n g) = S.D i := by
    apply product_ext
    intro f
    have ha : R.act g (wordAt i f) = wordAt (R.onLabel g ∘ i) (g.onTest ∘ f) := by
      simp only [Labels.act,wordAt,List.map_ofFn,comp_def]
    rw [ContinuousLinearMap.comp_apply,act_product,← S.on_product,← S.on_product,
      ← ha,h.invariant]
  exact DFunLike.congr_fun he F

end Distributions
end TensorWightman.QFT.JointVacuum
