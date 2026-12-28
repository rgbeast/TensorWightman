module

public import TensorWightman.Evaluation
public import TensorWightman.DifferenceCoordinates
public import TensorWightman.DifferenceSpectrum

@[expose] public section

/-!
# Basepoint integration is Fourier restriction at total momentum zero

The calculation on tensor products in basepoint and difference
coordinates uses the triangular volume identity and summation by
parts. Continuity in the joint Schwartz topology gives the formula
for arbitrary tests. This also proves the Schwartz regularity of the
fibre integral without differentiating it under the integral sign.
-/

noncomputable section
open MeasureTheory Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.JointVacuum
open Profile Tube Multi
open Last (mom pos)

variable {n : ℕ}

lemma phase_inner (p : Four) (x : H4) :
    ⟪mom.symm p,x⟫_ℝ = mink (pos.symm x) p := by
  have h := Last.pairing (pos.symm x) (mom.symm p)
  rw [pos.apply_symm_apply,mom.apply_symm_apply] at h
  exact h

lemma path_phase_sum (a : H4) (ξ : Positions n) (p : Points n) :
    (∑ i, ⟪mom.symm (zeroTotal n p i),path a ξ i⟫_ℝ) =
      ∑ i, ⟪mom.symm (p i),ξ i⟫_ℝ := by
  simp_rw [phase_inner]
  let x : Points (n+1) := fun i => pos.symm (path a ξ i)
  change (∑ i, mink (x i) (zeroTotal n p i)) = _
  rw [← sum_by_parts,sums_zeroTotal,Fin.sum_univ_succ]
  have hz (y : Four) : mink y 0 = 0 := by simp [mink,Pairing.dot]
  have he (i : Fin n) : delta (n+1) x i.succ = pos.symm (ξ i) := by
    change jump x i.succ = _
    rw [jump_succ]
    dsimp only [x]
    rw [← map_sub,path_succ,add_sub_cancel_left]
  simp only [Wightman.System.prepend,Fin.cons_zero,Fin.cons_succ,hz,zero_add]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun y => mink y (p i)) (he i)

lemma path_phase_prod (a : H4) (ξ : Positions n) (p : Points n) :
    (∏ i, Last.wave (path a ξ i) (mom.symm (zeroTotal n p i))) =
      ∏ i, Last.wave (ξ i) (mom.symm (p i)) := by
  simp only [Last.wave,← Complex.exp_sum,← Finset.sum_mul,← Complex.ofReal_sum,path_phase_sum]

theorem reduce_tensor (f : SchwartzMap H4 ℂ) (G : JointTest n) :
    reduce n (changeVariables (differences n) (Tests.tensor f G)) =
      (∫ a, f a) • G := by
  apply (toMomentum n).injective
  rw [reduce_momentum,_root_.map_smul]
  apply SchwartzMap.ext
  intro p
  rw [restrict_apply,smul_apply,smul_eq_mul,toMomentum_apply,toMomentum_apply,
    ← (path_volume n).integral_comp (differences n).symm.toHomeomorph.measurableEmbedding,
    ← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with u
  rw [change_apply,ContinuousLinearEquiv.apply_symm_apply]
  change f u.1 * G u.2 * (∏ i, Last.wave (path u.1 u.2 i) (mom.symm (zeroTotal n p i))) = _
  rw [path_phase_prod,mul_assoc]

def alongBase (ξ : Positions n) :
    SchwartzMap (H4 × Positions n) ℂ →L[ℂ] SchwartzMap H4 ℂ :=
  (Tests.atSlice ξ).comp (changeVariables
    (ContinuousLinearEquiv.prodComm ℝ (Positions n) H4)).toContinuousLinearMap

theorem path_integrable (F : JointTest (n+1)) (ξ : Positions n) :
    Integrable (fun a => F (path a ξ)) :=
  (alongBase ξ (changeVariables (differences n).symm F)).integrable

theorem reduce_integral (F : JointTest (n+1)) (ξ : Positions n) :
    reduce n F ξ = ∫ a, F (path a ξ) := by
  let L := (TensorWightman.pointEvaluation ξ).comp ((reduce n).comp
    (changeVariables (differences n)).toContinuousLinearMap)
  let R := (SchwartzMap.integralCLM ℂ volume).comp (alongBase ξ)
  have he : L = R := by
    apply Tests.tensor_ext
    intro f G
    change reduce n (changeVariables (differences n) (Tests.tensor f G)) ξ =
      ∫ a, f a * G ξ
    rw [reduce_tensor,smul_apply,smul_eq_mul,integral_mul_const]
  let K := changeVariables (differences n).symm F
  have hk : changeVariables (differences n) K = F := by
    apply SchwartzMap.ext
    intro x
    rw [change_apply]
    exact congrArg F ((differences n).symm_apply_apply x)
  calc
    reduce n F ξ = L K := by
      change _ = reduce n (changeVariables (differences n) K) ξ
      rw [hk]
    _ = R K := DFunLike.congr_fun he _
    _ = _ := rfl

end TensorWightman.QFT.JointVacuum
