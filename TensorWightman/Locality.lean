module

public import TensorWightman.Distributions

@[expose] public section

/-!
# Locality with spectators

Adjacent exchange in a joint distribution implies commutation at
spacelike separation with any number of fixed fields on either side.
The product test may have noncompact spectators.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.JointVacuum
open Profile Tube Wightman Reconstruction
open Corr (SpaceTest)

variable {L X : Type} {n : ℕ}

lemma product_support (f : Fin n → SpaceTest) (k : Fin n) :
    tsupport (product f) ⊆ (fun x : Positions n => x k) ⁻¹' tsupport (f k) := by
  apply closure_minimal _ ((isClosed_tsupport _).preimage (continuous_apply k))
  intro x hx
  apply subset_closure
  intro h
  apply hx
  rw [product_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ k) h

lemma support_separated (f : Fin (n+2) → SpaceTest) (k : Fin (n+1))
    (h : Separate (f k.castSucc) (f k.succ)) :
    tsupport (product f) ⊆ spacelike k :=
  fun _ hx => h _ (product_support f k.castSucc hx) _ (product_support f k.succ hx)

lemma adjacent_zero (a b : X) (v : Fin n → X) :
    (Fin.cons a (Fin.cons b v) : Fin (n+2) → X) ∘ adjacent 0 =
      Fin.cons b (Fin.cons a v) := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · simp [adjacent]
  · refine Fin.cases ?_ (fun i => ?_) j
    · simp [adjacent]
    · have h : i.succ.succ ≠ (1 : Fin (n+2)) := by
        change i.succ.succ ≠ (0 : Fin (n+1)).succ
        exact fun e => i.succ_ne_zero (Fin.succ_injective _ e)
      simp [adjacent,Equiv.swap_apply_def,Fin.succ_ne_zero,h]

lemma adjacent_succ (k : Fin (n+1)) (a : X) (v : Fin (n+2) → X) :
    (Fin.cons a v : Fin (n+3) → X) ∘ adjacent k.succ =
      Fin.cons a (v ∘ adjacent k) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [adjacent,Equiv.swap_apply_def,
      Ne.symm k.castSucc.succ_ne_zero,Ne.symm k.succ.succ_ne_zero]
  · simp only [comp_apply,adjacent,← Fin.succ_castSucc,Equiv.swap_apply_def,
      Fin.succ_inj,Fin.cons_succ]
    split_ifs <;> rw [Fin.cons_succ]

lemma pair_index (l r : Words L) (u v : L) (f g : SpaceTest) :
    ∃ n, ∃ i : Fin (n+2) → L, ∃ t : Fin (n+2) → SpaceTest, ∃ k : Fin (n+1),
      wordAt i t = l ++ (u,f)::(v,g)::r ∧ t k.castSucc = f ∧ t k.succ = g ∧
      wordAt (i ∘ adjacent k) (t ∘ adjacent k) = l ++ (v,g)::(u,f)::r := by
  induction l with
  | nil =>
    refine ⟨r.length,Fin.cons u (Fin.cons v (fun j => (r.get j).1)),
      Fin.cons f (Fin.cons g (fun j => (r.get j).2)),0,?_⟩
    rw [adjacent_zero,adjacent_zero,wordAt_cons,wordAt_cons,word_get,
      wordAt_cons,wordAt_cons,word_get]
    simp only [List.nil_append,Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ,and_self]
  | cons a l ih =>
    obtain ⟨n,i,t,k,h,hu,hv,he⟩ := ih
    refine ⟨n+1,Fin.cons a.1 i,Fin.cons a.2 t,k.succ,?_⟩
    rw [adjacent_succ,adjacent_succ,wordAt_cons,wordAt_cons,h,he,← Fin.succ_castSucc,
      Fin.cons_succ,Fin.cons_succ,hu,hv]
    simp

variable [AddCommGroup L] [Module ℂ L]

namespace Distributions
variable (S : Distributions L)

lemma exchange (h : S.Local) (l r : Words L) (u v : L) (f g : SpaceTest)
    (hs : Separate f g) :
    S.words.W (l ++ (u,f)::(v,g)::r) = S.words.W (l ++ (v,g)::(u,f)::r) := by
  obtain ⟨n,i,t,k,he,hf,hg,he'⟩ := pair_index l r u v f g
  have ht : Separate (t k.castSucc) (t k.succ) := by rw [hf,hg]; exact hs
  rw [← he,← he',S.on_product,S.on_product,← permute_product]
  exact h i k _ (support_separated t k ht)

theorem local_words (h : S.Local) : S.words.Local :=
  fun u v f g _ _ hs l r => S.exchange h l r u v f g hs

/-- All four scalar reconstruction hypotheses follow from joint distributions. -/
theorem conditions {R : Labels L} (h : S.Axioms R) : Conditions S.words R where
  covariant := S.covariant_words h.covariant
  locality := S.local_words h.locality
  forward l := S.forward_words h.spectrum l l
  cluster := S.cluster_words h.cluster

end Distributions
end TensorWightman.QFT.JointVacuum
