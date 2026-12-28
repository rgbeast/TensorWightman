module

public import TensorWightman.TimeFirst

@[expose] public section

/-!
# Fourier conventions and the forward cone

The time-first test Fourier transform has the Mathlib negative phase.
Our `toPosition` reads the same test at the covector obtained from
physical four-momentum by lowering the spatial indices and dividing
by `2π`. Both operations preserve the product of forward cones. The
rotation used in the comparison is an isometry in every arity.
-/

noncomputable section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace RealInnerProductSpace FourierTransform ComplexConjugate

namespace TensorWightman.QFT.Scalar.TimeFirst
open Profile Tube JointVacuum

variable {n : ℕ}

def flat (n : ℕ) : Events n ≃L[ℝ] Flat n :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x => WithLp.toLp 2 (fun k => x k.1 k.2)
    invFun := fun y i j => y (i,j)
    left_inv := by intro x; rfl
    right_inv := by intro y; rfl
    map_add' := by intro x y; rfl
    map_smul' := by intro c x; rfl }

lemma flat_apply (x : Positions n) :
    flat n (chart n x) = flatten n (Wightman.ordered ∘ x) := rfl

def rotation (n : ℕ) : Flat n ≃ₗᵢ[ℝ] Flat n where
  toLinearEquiv := ((flatten n).symm.trans ((chart n).trans (flat n))).toLinearEquiv
  norm_map' := by
    intro x
    obtain ⟨y,rfl⟩ := (flatten n).surjective x
    change ‖flat n (chart n ((flatten n).symm (flatten n y)))‖ = _
    rw [ContinuousLinearEquiv.symm_apply_apply,flat_apply,norm_eq_sqrt_real_inner,
      norm_eq_sqrt_real_inner,flatten_inner,flatten_inner]
    apply congrArg Real.sqrt
    exact Finset.sum_congr rfl fun i _ => orderedIsometry.inner_map_map (y i) (y i)

lemma rotation_apply (x : Positions n) :
    rotation n (flatten n x) = flat n (chart n x) := by
  change flat n (chart n ((flatten n).symm (flatten n x))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

def fourier (n : ℕ) : Test n ≃L[ℂ] Test n :=
  ((changeVariables (flat n).symm).trans (FourierTransform.fourierCLE ℂ (SchwartzMap _ ℂ))).trans
    (changeVariables (flat n))

theorem fourier_apply (φ : Test n) (x : Events n) :
    fourier n φ x = 𝓕 (⇑φ ∘ (flat n).symm) (flat n x) := by
  change (FourierTransform.fourierCLE ℂ (SchwartzMap _ ℂ)) (changeVariables (flat n).symm φ) _ = _
  rw [FourierTransform.fourierCLE_apply,SchwartzMap.fourier_coe]
  rfl

def waveNumber (n : ℕ) : Points n ≃L[ℝ] Events n :=
  (frequencies n).trans ((flatten n).symm.trans (chart n))

theorem waveNumber_apply (p : Points n) (i : Fin n) :
    waveNumber n p i = front ((2*π)⁻¹ • Last.mom.symm (p i)) := by
  change front ((flatten n).symm ((2*π)⁻¹ • flatten n (Last.mom.symm ∘ p)) i) = _
  rw [_root_.map_smul,ContinuousLinearEquiv.symm_apply_apply]
  rfl

theorem waveNumber_coords (p : Points n) (i : Fin n) :
    waveNumber n p i = (2*π)⁻¹ •
      (![ (p i).1, -(p i).2.1, -(p i).2.2.1, -(p i).2.2.2] : Point) := by
  rw [waveNumber_apply,_root_.map_smul]
  rfl

lemma future_scale {c : ℝ} (hc : 0 < c) (x : H4) :
    c • x ∈ Last.futureSet ↔ x ∈ Last.futureSet := by
  have he : Last.spatial (c • x) = c • Last.spatial x := _root_.map_smul Cluster.spaceMap c x
  change ‖Last.spatial (c • x)‖ ≤ c * x 3 ↔ ‖Last.spatial x‖ ≤ x 3
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hc,mul_le_mul_iff_right₀ hc]

theorem waveNumber_future (p : Points n) (i : Fin n) :
    waveNumber n p i ∈ Future ↔ future (p i) := by
  rw [waveNumber_apply,front_future,future_scale (by positivity : 0 < (2*π)⁻¹),
    ← Last.mom_future,ContinuousLinearEquiv.apply_symm_apply]

theorem waveNumber_cone (p : Points n) :
    (∀ i, waveNumber n p i ∈ Future) ↔ p ∈ causal n := by
  simp only [waveNumber_future,causal,mem_ofPred_eq]

theorem transport_fourier (φ : Test n) :
    transport n (fourier n φ) = toPosition n (changeVariables (waveNumber n) φ) := by
  apply SchwartzMap.ext
  intro x
  rw [transport_apply,fourier_apply,← rotation_apply,
    ← Real.fourier_comp_linearIsometry]
  let F := changeVariables (frequencies n).symm (changeVariables (waveNumber n) φ)
  change _ = (FourierTransform.fourierCLE ℂ (SchwartzMap _ ℂ)) F (flatten n x)
  rw [FourierTransform.fourierCLE_apply,SchwartzMap.fourier_coe]
  have he : (⇑φ ∘ (flat n).symm) ∘ rotation n = ⇑F := by
    funext y
    change φ ((flat n).symm (flat n (chart n ((flatten n).symm y)))) =
      φ (waveNumber n ((frequencies n).symm y))
    rw [ContinuousLinearEquiv.symm_apply_apply]
    change _ = φ (chart n ((flatten n).symm (frequencies n ((frequencies n).symm y))))
    rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [he]

theorem transport_inverse (φ : Test n) :
    toMomentum n (transport n (fourier n φ)) = changeVariables (waveNumber n) φ := by
  rw [transport_fourier,momentum_position]

end TensorWightman.QFT.Scalar.TimeFirst
