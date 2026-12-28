module

public import TensorWightman.WightmanAxioms

@[expose] public section

/-!
# Ordered product tests with component spectators

The input indices need no vector space structure. Every pair of
linear-label spectators acts through a finite sum of component pairs.
The expansion coefficients are independent of the inserted block,
including its length. It therefore preserves linear identities that
mix different numbers of fields.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.ComponentData
open Profile Tube Reconstruction JointVacuum
open Fields (Index)
open Corr (SpaceTest)
open TensorLabels (Space component)

variable {Tag : Type} {r : Tag → ℕ} {D : Kernels r}

abbrev ComponentList (r : Tag → ℕ) := List (Index r × SpaceTest)

/-- Evaluate the input distributions on the ordered product of all tests. -/
def read (D : Kernels r) (l : ComponentList r) : ℂ :=
  D (fun j => (l.get j).1) (product (fun j => (l.get j).2))

def liftList (l : ComponentList r) : Words (Space r) :=
  l.map (fun p => (component p.1,p.2))

lemma lift_append (l m : ComponentList r) : liftList (l ++ m) = liftList l ++ liftList m :=
  by simp [liftList]

lemma lift_word (l : ComponentList r) : liftList l =
    wordAt (component ∘ fun j => (l.get j).1) (fun j => (l.get j).2) := by
  unfold liftList
  conv_lhs => rw [← List.ofFn_get l,List.map_ofFn]
  rfl

lemma read_lift (h : WightmanAxioms D) (l : ComponentList r) :
    h.data.distributions.words.W (liftList l) = read D l := by
  rw [lift_word,Distributions.on_product,Data.recovers]
  rfl

lemma label_expansion (u : Space r) :
    (∑ i : u.support, u i • component i) = u := by
  rw [Finset.univ_eq_attach,Finset.sum_attach u.support (fun i => u i • component i)]
  simp only [component,Finsupp.smul_single,smul_eq_mul,mul_one]
  exact u.sum_single

/-- The expansion can be inserted in any external context. -/
theorem expand_block (W : Functionals (Space r)) (l : Words (Space r)) :
    ∃ (I : Type) (_ : Fintype I) (c : I → ℂ) (v : I → ComponentList r),
      ∀ a b, W.W (a ++ l ++ b) = ∑ i, c i * W.W (a ++ liftList (v i) ++ b) := by
  induction l with
  | nil => exact ⟨Unit,inferInstance,fun _ => 1,fun _ => [],fun a b => by simp [liftList]⟩
  | cons p l ih =>
    obtain ⟨u,f⟩ := p
    obtain ⟨I,fI,c,v,hv⟩ := ih
    let : Fintype I := fI
    refine ⟨(↥u.support × I),inferInstance,fun i => u i.1 * c i.2,
      fun i => (i.1.1,f)::v i.2,?_⟩
    intro a b
    obtain ⟨T,hT⟩ := W.slots a (l ++ b)
    rw [List.append_assoc,List.cons_append,hT]
    have hu : T u = ∑ i : u.support, u i • T (component i) := by
      simpa only [map_sum,map_smul] using! (congrArg T (label_expansion u)).symm
    rw [hu,sum_apply,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_apply,smul_eq_mul,← hT]
    have ha := hv (a ++ [(component i.1,f)]) b
    simp only [List.append_assoc,List.cons_append,List.nil_append] at ha
    rw [ha,Finset.mul_sum]
    simp only [mul_assoc,liftList,List.map_cons,List.append_assoc,List.cons_append]

theorem expand_spectators (h : WightmanAxioms D) (a b : Words (Space r)) :
    ∃ (I : Type) (_ : Fintype I) (c : I → ℂ) (l r' : I → ComponentList r),
      ∀ v : ComponentList r, h.data.distributions.words.W (a ++ liftList v ++ b) =
        ∑ i, c i * read D (l i ++ v ++ r' i) := by
  let W := h.data.distributions.words
  obtain ⟨I,fI,c,l,hl⟩ := expand_block W a
  obtain ⟨J,fJ,d,w,hw⟩ := expand_block W b
  let : Fintype I := fI
  let : Fintype J := fJ
  refine ⟨I × J,inferInstance,fun z => c z.1 * d z.2,fun z => l z.1,fun z => w z.2,?_⟩
  intro v
  have he := hl [] (liftList v ++ b)
  simp only [List.nil_append] at he
  change W.W _ = _
  rw [List.append_assoc,he,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ht := hw (liftList (l i) ++ liftList v) []
  simp only [List.append_nil,List.append_assoc] at ht
  rw [ht,Finset.mul_sum]
  simp only [← read_lift h,lift_append,List.append_assoc,mul_assoc]
  rfl

/-- A linear relation between arbitrary inserted blocks extends from
basis spectators to every pair of linear-label spectators. -/
theorem relation (h : WightmanAxioms D) {I : Type} [Fintype I]
    (c : I → ℂ) (v : I → ComponentList r)
    (he : ∀ a b, ∑ i, c i * read D (a ++ v i ++ b) = 0)
    (a b : Words (Space r)) :
    ∑ i, c i * h.data.distributions.words.W (a ++ liftList (v i) ++ b) = 0 := by
  obtain ⟨J,fJ,d,l,w,hw⟩ := expand_spectators h a b
  let : Fintype J := fJ
  simp_rw [hw,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [← mul_zero (d j),← he (l j) (w j),Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

end TensorWightman.QFT.ComponentData
