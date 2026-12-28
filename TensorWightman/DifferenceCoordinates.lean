module

public import TensorWightman.Coordinates

@[expose] public section

/-!
# Lebesgue measure in difference coordinates

Split off the first point. Subtracting it from every remaining point
is a translation on each fibre and preserves the product measure.
Iterating gives the ordinary basepoint and successive differences,
with no Jacobian factor.
-/

noncomputable section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.JointVacuum
open Profile

variable {n : ℕ}

/-- Positions with basepoint `a` and prescribed successive differences. -/
def path (a : H4) (ξ : Positions n) (i : Fin (n+1)) : H4 :=
  a + ∑ j : Fin n with j.val < i.val, ξ j

lemma path_zero (a : H4) (ξ : Positions n) : path a ξ 0 = a := by simp [path]

lemma path_succ (a : H4) (ξ : Positions n) (i : Fin n) :
    path a ξ i.succ = path a ξ i.castSucc + ξ i := by
  have he : Finset.univ.filter (fun j : Fin n => j.val < i.succ.val) =
      insert i (Finset.univ.filter (fun j => j.val < i.castSucc.val)) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,show i.castSucc.val = i.val by rfl,
      Fin.val_succ,Fin.ext_iff]
    omega
  rw [path,path,he,Finset.sum_insert (by simp)]
  abel

def differences (n : ℕ) : Positions (n+1) ≃L[ℝ] H4 × Positions n :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x => (x 0,fun k => x k.succ - x k.castSucc)
    invFun := fun p => path p.1 p.2
    left_inv := by
      intro x
      funext k
      change path (x 0) (fun i => x i.succ - x i.castSucc) k = x k
      induction k using Fin.induction with
      | zero => exact path_zero _ _
      | succ i ih =>
        rw [path_succ,ih]
        abel
    right_inv := by
      rintro ⟨a,ξ⟩
      refine Prod.ext (path_zero _ _) (funext fun i => ?_)
      change path a ξ i.succ - path a ξ i.castSucc = _
      rw [path_succ,add_sub_cancel_left]
    map_add' := by
      intro x y
      exact Prod.ext rfl (funext fun i => by
        change (x i.succ + y i.succ) - (x i.castSucc + y i.castSucc) =
          (x i.succ - x i.castSucc) + (y i.succ - y i.castSucc)
        abel)
    map_smul' := by
      intro c x
      exact Prod.ext rfl (funext fun i => (smul_sub c (x i.succ) (x i.castSucc)).symm) }

def splitPoints (n : ℕ) : Positions (n+1) ≃ᵐ H4 × Positions n :=
  MeasurableEquiv.piFinSuccAbove (fun _ => H4) 0

lemma splitPoints_apply (x : Positions (n+1)) : splitPoints n x = (x 0,Fin.tail x) := by
  refine Prod.ext rfl ?_
  funext i
  change x (Fin.succAbove 0 i) = x i.succ
  rw [Fin.zero_succAbove]

lemma splitPoints_volume (n : ℕ) : MeasurePreserving (splitPoints n) :=
  volume_preserving_piFinSuccAbove (fun _ => H4) 0

def offsetRest (n : ℕ) (p : H4 × Positions n) : H4 × Positions n :=
  (p.1,p.2 - fun _ => p.1)

lemma offsetRest_volume (n : ℕ) : MeasurePreserving (offsetRest n) := by
  have hm : Measurable (offsetRest n) := (show Continuous (offsetRest n) by
    unfold offsetRest
    fun_prop).measurable
  refine ⟨hm,?_⟩
  ext s hs
  rw [Measure.map_apply hm hs]
  change (volume.prod volume) (offsetRest n ⁻¹' s) = (volume.prod volume) s
  rw [Measure.prod_apply (hm hs),Measure.prod_apply hs]
  apply lintegral_congr
  intro a
  exact (measurePreserving_sub_right (volume : Measure (Positions n)) (fun _ => a)).measure_preimage
    (hs.preimage ((measurable_const (a := a)).prodMk measurable_id)).nullMeasurableSet

/-- The first coordinate followed by all successive increments. -/
def incrementList : {n : ℕ} → Positions n → Positions n
  | 0, x => x
  | _+1, x => Fin.cons (x 0) (fun k => x k.succ - x k.castSucc)

lemma split_incrementList (x : Positions (n+1)) :
    splitPoints n (incrementList x) = differences n x := by
  rw [splitPoints_apply,incrementList,Fin.cons_zero,Fin.tail_cons]
  rfl

lemma incrementList_rec (n : ℕ) :
    @incrementList (n+1) = (splitPoints n).symm ∘ Prod.map id (@incrementList n) ∘
      offsetRest n ∘ splitPoints n := by
  funext x
  apply (splitPoints n).injective
  rw [split_incrementList,comp_apply,MeasurableEquiv.apply_symm_apply]
  simp only [Function.comp_apply,splitPoints_apply,Prod.map,offsetRest]
  refine Prod.ext rfl (funext fun i => ?_)
  change x i.succ - x i.castSucc = incrementList (Fin.tail x - fun _ => x 0) i
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [incrementList]
    cases i using Fin.cases with
    | zero => rw [Fin.cons_zero]; rfl
    | succ j =>
      rw [Fin.cons_succ]
      simp only [Pi.sub_apply,Fin.tail_def,Fin.succ_castSucc]
      abel

lemma incrementList_volume (n : ℕ) : MeasurePreserving (@incrementList n) := by
  induction n with
  | zero => exact MeasurePreserving.id _
  | succ n ih =>
    rw [incrementList_rec]
    exact ((splitPoints_volume n).symm (splitPoints n)).comp
      (((MeasurePreserving.id _).prod ih).comp ((offsetRest_volume n).comp (splitPoints_volume n)))

theorem differences_volume (n : ℕ) : MeasurePreserving (differences n) := by
  rw [show ⇑(differences n) = splitPoints n ∘ @incrementList (n+1)
    from funext fun x => (split_incrementList x).symm]
  exact (splitPoints_volume n).comp (incrementList_volume _)

theorem path_volume (n : ℕ) : MeasurePreserving (differences n).symm :=
  (differences_volume n).symm (differences n).toHomeomorph.toMeasurableEquiv

end TensorWightman.QFT.JointVacuum
