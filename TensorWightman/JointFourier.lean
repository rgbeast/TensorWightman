module

public import TensorWightman.Coordinates
public import TensorWightman.Restriction

@[expose] public section

/-!
# The joint physical Fourier transform

The test transform uses a positive phase. An individual momentum is
given in physical time-first coordinates. Its dual Euclidean coordinate
is `Last.mom.symm` divided by `2π`. All arities use the same construction.
-/

noncomputable section
open MeasureTheory Function Set Filter Topology
open scoped Real InnerProductSpace RealInnerProductSpace FourierTransform

namespace TensorWightman.QFT.JointVacuum
open Profile Tube Wightman Reconstruction
open Corr (SpaceTest)
open Last (mom pos wave)

variable {n : ℕ}

def frequencies (n : ℕ) : Points n ≃L[ℝ] Flat n :=
  ((onEach mom.symm n).trans (flatten n)).trans
    (LinearEquiv.toContinuousLinearEquiv
      (LinearEquiv.smulOfUnit (Units.mk0 (2*π)⁻¹ (by positivity))))

lemma phase_sum (x : Positions n) (p : Points n) :
    2*π * ⟪flatten n x, frequencies n p⟫_ℝ = ∑ i, ⟪mom.symm (p i),x i⟫_ℝ := by
  change 2*π * ⟪flatten n x, (2*π)⁻¹ • flatten n (mom.symm ∘ p)⟫_ℝ = _
  rw [real_inner_smul_right,mul_inv_cancel_left₀ (by positivity : 2*π ≠ 0),flatten_inner]
  exact Finset.sum_congr rfl (fun i _ => real_inner_comm _ _)

/-- A continuous complex linear equivalence on full joint test spaces. -/
def toMomentum (n : ℕ) : JointTest n ≃L[ℂ] RawTest n :=
  ((changeVariables (flatten n).symm).trans
    (FourierTransform.fourierCLE ℂ (SchwartzMap _ ℂ)).symm).trans (changeVariables (frequencies n))

def toPosition (n : ℕ) := (toMomentum n).symm

lemma momentum_position (F : RawTest n) : toMomentum n (toPosition n F) = F :=
  (toMomentum n).apply_symm_apply F

lemma position_momentum (F : JointTest n) : toPosition n (toMomentum n F) = F :=
  (toMomentum n).symm_apply_apply F

/-- Product Lebesgue measure and the Minkowski sign convention. -/
theorem toMomentum_apply (F : JointTest n) (p : Points n) :
    toMomentum n F p = ∫ x : Positions n, F x * ∏ i, wave (x i) (mom.symm (p i)) := by
  let G := changeVariables (flatten n).symm F
  change (FourierTransform.fourierCLE ℂ (SchwartzMap _ ℂ)).symm G (frequencies n p) = _
  rw [FourierTransform.fourierCLE_symm_apply,SchwartzMap.fourierInv_coe,Real.fourierInv_eq',
    ← (flatten_volume n).integral_comp (flatten n).toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with x
  have he : G (flatten n x) = F x :=
    congrArg F ((flatten n).symm_apply_apply x)
  rw [he,phase_sum,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum,smul_eq_mul,mul_comm]
  rfl

lemma transform_apply (f : SpaceTest) (p : Four) :
    transform f p = ∫ x : H4, f x * wave x (mom.symm p) := by
  change Corr.forward (original f) p = _
  rw [Corr.forward_apply,← ordered_volume.integral_comp ordered.toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with x
  have he := Last.pairing (pos.symm x) (mom.symm p)
  rw [pos.apply_symm_apply,mom.apply_symm_apply] at he
  have hc : coords.symm (ordered x) = pos.symm x := coords.symm_apply_apply _
  rw [original_apply,ordered.symm_apply_apply,hc,wave,he,character]

/-- Elementary spacetime tests as genuine Schwartz functions of all events. -/
def product (f : Fin n → SpaceTest) : JointTest n :=
  changeVariables (onEach pos.symm n) (Lists.simple (changeVariables pos ∘ f))

lemma product_apply (f : Fin n → SpaceTest) (x : Positions n) :
    product f x = ∏ i, f i (x i) := by
  rw [product,change_apply,Lists.simple_eval]
  apply Finset.prod_congr rfl
  intro i _
  change f i (pos (pos.symm (x i))) = _
  rw [pos.apply_symm_apply]

theorem product_momentum (f : Fin n → SpaceTest) :
    toMomentum n (product f) = elementary f := by
  apply SchwartzMap.ext
  intro p
  rw [toMomentum_apply,elementary_apply]
  simp_rw [transform_apply]
  rw [← integral_fintype_prod_eq_prod (ι := Fin n) (E := fun _ => H4)
    (fun i x => f i x * wave x (mom.symm (p i)))]
  apply integral_congr_ae
  filter_upwards with x
  rw [product_apply,Finset.prod_mul_distrib]

lemma position_elementary (f : Fin n → SpaceTest) :
    toPosition n (elementary f) = product f := by
  rw [← product_momentum,position_momentum]

lemma position_simple (f : Fin n → Modulation.Test) :
    toPosition n (Lists.simple f) = product (System.smear ∘ f) := by
  rw [← elementary_smear,position_elementary]

lemma empty_product (f : Fin 0 → SpaceTest) (x : Positions 0) : product f x = 1 := by
  rw [product_apply,Finset.prod_of_isEmpty]

lemma empty_transform (f : Fin 0 → SpaceTest) :
    toMomentum 0 (product f) = Lists.one := product_momentum f

/-- Equality on all products determines a joint tempered distribution. -/
theorem product_ext {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T U : JointTest n →L[ℂ] E} (h : ∀ f, T (product f) = U (product f)) : T = U := by
  have he : T.comp (toPosition n).toContinuousLinearMap =
      U.comp (toPosition n).toContinuousLinearMap := by
    apply Lists.ext
    intro f
    change T (toPosition n (Lists.simple f)) = U (toPosition n (Lists.simple f))
    rw [position_simple,h]
  ext F
  have e : T (toPosition n (toMomentum n F)) = U (toPosition n (toMomentum n F)) :=
    DFunLike.congr_fun he (toMomentum n F)
  rwa [position_momentum] at e

end TensorWightman.QFT.JointVacuum
