module

public import TensorWightman.TimeOrientation

@[expose] public section

/-!
# Proper orthochronous matrices in time-first coordinates

The defining matrix equations are equivalent to our determinant,
quadratic form and cone conditions. The inverse used on tests is
the metric transpose, with both inverse identities proved below.
-/

noncomputable section
open Set Function Matrix
open scoped Real InnerProductSpace

namespace TensorWightman.QFT.Scalar.TimeFirst
open Profile

abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

def metric : Mat := diagonal (fun i => if i = 0 then -1 else 1)
def metricInverse (A : Mat) : Mat := metric * Aᵀ * metric

def ProperMatrix (A : Mat) : Prop :=
  Aᵀ * metric * A = metric ∧ A.det = 1 ∧ 1 ≤ A 0 0

lemma metric_mul : metric * metric = 1 := by
  rw [metric,diagonal_mul_diagonal,← diagonal_one]
  apply congrArg (Matrix.diagonal (α := ℝ) (n := Fin 4))
  funext i
  split <;> norm_num

lemma quadratic (x : Point) : x ⬝ᵥ (metric *ᵥ x) = square x := by
  simp [dotProduct,metric,mulVec_diagonal,Fin.sum_univ_four,square,spaceSq,Fin.sum_univ_three,
    show (2 : Fin 3).succ = (3 : Fin 4) by rfl]
  ring

lemma polarize (x y : Point) :
    square (x+y) = square x + 2 * (x ⬝ᵥ (metric *ᵥ y)) + square y := by
  simp [dotProduct,metric,mulVec_diagonal,Fin.sum_univ_four,square,spaceSq,Fin.sum_univ_three,
    show (2 : Fin 3).succ = (3 : Fin 4) by rfl]
  ring

lemma pair_matrix (A : Mat) (x y : Point) :
    x ⬝ᵥ ((Aᵀ * metric * A) *ᵥ y) = (A *ᵥ x) ⬝ᵥ (metric *ᵥ (A *ᵥ y)) := by
  rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]

theorem metric_iff (A : Mat) :
    Aᵀ * metric * A = metric ↔ ∀ x : Point, square (A *ᵥ x) = square x := by
  constructor
  · intro h x
    rw [← quadratic,← pair_matrix,h,quadratic]
  intro h
  have hp (x y : Point) : x ⬝ᵥ ((Aᵀ * metric * A) *ᵥ y) = x ⬝ᵥ (metric *ᵥ y) := by
    rw [pair_matrix]
    have he := h (x+y)
    rw [mulVec_add,polarize,h,h,polarize] at he
    linarith
  ext i j
  have he := hp (Pi.single i 1) (Pi.single j 1)
  rw [single_dotProduct,single_dotProduct,one_mul,one_mul,mulVec_single_one,
    mulVec_single_one] at he
  exact he

variable {A : Mat}

theorem ProperMatrix.inverse_left (h : ProperMatrix A) : metricInverse A * A = 1 := by
  rw [metricInverse,mul_assoc metric Aᵀ metric,mul_assoc,h.1,metric_mul]

theorem ProperMatrix.inverse_right (h : ProperMatrix A) : A * metricInverse A = 1 :=
  mul_eq_one_comm.mp h.inverse_left

def endomorphism (A : Mat) : Last.Endom :=
  front.symm.toContinuousLinearMap.comp
    ((Matrix.toLin' A).toContinuousLinearMap.comp front.toContinuousLinearMap)

lemma front_endomorphism (A : Mat) (x : H4) :
    front (endomorphism A x) = A *ᵥ front x :=
  front.apply_symm_apply _

lemma endomorphism_det (A : Mat) :
    LinearMap.det (endomorphism A).toLinearMap = A.det := by
  refine (LinearMap.det_conj (Matrix.toLin' A) front.symm.toLinearEquiv).trans ?_
  rw [← LinearMap.det_toMatrix',LinearMap.toMatrix'_toLin']

lemma entry_time (A : Mat) : endomorphism A timeUnit 3 = A 0 0 := by
  have he : front timeUnit = Pi.single 0 1 := by
    funext i
    fin_cases i <;> norm_num [front_apply,timeUnit,Pi.single_apply]
  change front (endomorphism A timeUnit) 0 = _
  rw [front_endomorphism,he,mulVec_single_one]
  rfl

lemma endomorphism_metric (A : Mat) :
    Aᵀ * metric * A = metric ↔ ∀ x, Last.square (endomorphism A x) = Last.square x := by
  rw [metric_iff]
  constructor
  · intro h x
    have he := h (front x)
    rw [← front_endomorphism,square_front,square_front,neg_inj] at he
    exact he
  intro h y
  obtain ⟨x,rfl⟩ := front.surjective y
  rw [← front_endomorphism,square_front,h,square_front]

lemma endomorphism_cancel {B : Mat} (he : A * B = 1) :
    endomorphism A * endomorphism B = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply front.injective
  rw [mul_apply_eq_comp,front_endomorphism,front_endomorphism,
    mulVec_mulVec,he,one_mulVec]
  rfl

def ProperMatrix.unit (h : ProperMatrix A) : Last.Endomˣ where
  val := endomorphism A
  inv := endomorphism (metricInverse A)
  val_inv := endomorphism_cancel h.inverse_right
  inv_val := endomorphism_cancel h.inverse_left

def ProperMatrix.toProper (h : ProperMatrix A) : Last.Proper := by
  have hi : Injective (endomorphism A) := by
    have he : LeftInverse (endomorphism (metricInverse A)) (endomorphism A) := by
      intro x
      change (endomorphism (metricInverse A) * endomorphism A) x = x
      rw [endomorphism_cancel h.inverse_left]
      rfl
    exact he.injective
  have hs := (endomorphism_metric A).mp h.1
  exact ⟨h.unit,(endomorphism_det _).trans h.2.1,hs,
    (orientation_iff hi hs).mpr ((entry_time A).symm ▸ h.2.2)⟩

theorem ProperMatrix.action (h : ProperMatrix A) (x : H4) :
    front (h.toProper.val.val x) = A *ᵥ front x := front_endomorphism _ _

theorem ProperMatrix.inverse_action (h : ProperMatrix A) (x : H4) :
    front ((h.toProper.val⁻¹).val x) = metricInverse A *ᵥ front x := front_endomorphism _ _

def matrix (g : Last.Proper) : Mat :=
  LinearMap.toMatrix' (front.toLinearEquiv.toLinearMap.comp
    (g.val.val.toLinearMap.comp front.symm.toLinearEquiv.toLinearMap))

lemma matrix_action (g : Last.Proper) (x : H4) :
    matrix g *ᵥ front x = front (g.val.val x) := by
  rw [matrix,← Matrix.toLin'_apply,Matrix.toLin'_toMatrix']
  change front (g.val.val (front.symm (front x))) = _
  rw [front.symm_apply_apply]

lemma endomorphism_matrix (g : Last.Proper) : endomorphism (matrix g) = g.val.val := by
  apply ContinuousLinearMap.ext
  intro x
  apply front.injective
  rw [front_endomorphism,matrix_action]

theorem matrix_proper (g : Last.Proper) : ProperMatrix (matrix g) := by
  refine ⟨(endomorphism_metric _).mpr ?_,?_,?_⟩
  · rw [endomorphism_matrix]
    exact g.property.2.1
  · rw [← endomorphism_det,endomorphism_matrix]
    exact g.property.1
  rw [← entry_time (matrix g),endomorphism_matrix]
  have hi : Injective g.val.val := (show LeftInverse (g.val⁻¹).val g.val.val from
    Reconstruction.Frame.undo' g).injective
  exact (orientation_iff hi g.property.2.1).mp g.property.2.2

theorem matrix_inverse_action (g : Last.Proper) (x : H4) :
    metricInverse (matrix g) *ᵥ front x = front ((g.val⁻¹).val x) := by
  have he : (matrix_proper g).toProper = g :=
    Subtype.ext (Units.ext (endomorphism_matrix g))
  rw [← (matrix_proper g).inverse_action,he]

end TensorWightman.QFT.Scalar.TimeFirst
