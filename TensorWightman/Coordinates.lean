module

public import TensorWightman.Poincare

@[expose] public section

/-!
# Coordinates on an arbitrary finite product of Minkowski spaces

An event has three spatial coordinates and time last. Flattening a
tuple into a real Euclidean space preserves product Lebesgue measure.
The proof uses rectangles and also applies to the arity zero space.
-/

noncomputable section
open MeasureTheory Function Set Filter Topology
open scoped Real InnerProductSpace RealInnerProductSpace

namespace TensorWightman.QFT.JointVacuum
open Profile Tube Wightman

abbrev Positions (n : ℕ) := Fin n → H4
abbrev JointTest (n : ℕ) := SchwartzMap (Positions n) ℂ
abbrev Flat (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin 4)

variable {n : ℕ}

def flatten (n : ℕ) : Positions n ≃L[ℝ] Flat n :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x => WithLp.toLp 2 (fun k => x k.1 k.2)
    invFun := fun y i => WithLp.toLp 2 (fun j => y (i,j))
    left_inv := by intro x; rfl
    right_inv := by intro y; rfl
    map_add' := by intro x y; rfl
    map_smul' := by intro c x; rfl }

lemma flatten_inner (x y : Positions n) :
    ⟪flatten n x,flatten n y⟫_ℝ = ∑ i, ⟪x i,y i⟫_ℝ := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun i _ => (PiLp.inner_apply (x i) (y i) (𝕜 := ℝ)).symm)

lemma uncurry_volume {I J : Type} [Fintype I] [Fintype J] :
    MeasurePreserving (Function.uncurry : (I → J → ℝ) → I × J → ℝ) := by
  have hm : Measurable (Function.uncurry : (I → J → ℝ) → I × J → ℝ) :=
    measurable_pi_iff.mpr fun k => (measurable_pi_apply k.2).comp (measurable_pi_apply k.1)
  refine ⟨hm,(Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have he : Function.uncurry ⁻¹' (Set.pi univ s) =
      Set.pi univ (fun i => Set.pi univ (fun j => s (i,j))) := by
    ext x
    simp only [mem_preimage,mem_univ_pi,uncurry,Prod.forall]
  rw [he,volume_pi_pi,Fintype.prod_prod_type]
  exact Finset.prod_congr rfl (fun _ _ => volume_pi_pi _)

lemma flatten_volume (n : ℕ) : MeasurePreserving (flatten n) := by
  have h₁ : MeasurePreserving (fun x : Positions n =>
      fun i => WithLp.equiv 2 (Fin 4 → ℝ) (x i)) :=
    volume_preserving_pi (ι := Fin n) (α' := fun _ => H4) (β' := fun _ => Fin 4 → ℝ)
      (f := fun _ => WithLp.equiv 2 (Fin 4 → ℝ))
      (fun _ => PiLp.volume_preserving_ofLp _)
  exact (PiLp.volume_preserving_toLp (Fin n × Fin 4)).comp (uncurry_volume.comp h₁)

/-- The permutation from time-last to time-first coordinates. -/
def orderedIsometry : H4 ≃ₗᵢ[ℝ] H4 where
  toLinearEquiv := ordered.toLinearEquiv
  norm_map' x := by
    rw [norm_eq_sqrt_real_inner,norm_eq_sqrt_real_inner]
    apply congrArg Real.sqrt
    rw [PiLp.inner_apply,PiLp.inner_apply,Fin.sum_univ_four,Fin.sum_univ_four]
    change ⟪x 3,x 3⟫_ℝ + ⟪x 0,x 0⟫_ℝ + ⟪x 1,x 1⟫_ℝ + ⟪x 2,x 2⟫_ℝ = _
    abel

lemma ordered_volume : MeasurePreserving ordered := orderedIsometry.measurePreserving

section Change
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def changeVariables (e : X ≃L[ℝ] Y) : SchwartzMap Y ℂ ≃L[ℂ] SchwartzMap X ℂ where
  toLinearEquiv := {
    toLinearMap := (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e).toLinearMap
    invFun := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm
    left_inv := fun f => SchwartzMap.ext fun p => congrArg f (e.apply_symm_apply p)
    right_inv := fun f => SchwartzMap.ext fun p => congrArg f (e.symm_apply_apply p) }
  continuous_toFun := (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e).continuous
  continuous_invFun := (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm).continuous

lemma change_apply (e : X ≃L[ℝ] Y) (F : SchwartzMap Y ℂ) (x : X) :
    changeVariables e F x = F (e x) := rfl

def onEach (e : X ≃L[ℝ] Y) (n : ℕ) : (Fin n → X) ≃L[ℝ] (Fin n → Y) where
  toLinearEquiv := {
    toFun := fun x i => e (x i)
    invFun := fun y i => e.symm (y i)
    left_inv := fun x => funext fun i => e.symm_apply_apply (x i)
    right_inv := fun y => funext fun i => e.apply_symm_apply (y i)
    map_add' := by intro x y; funext i; exact map_add e (x i) (y i)
    map_smul' := by intro c x; funext i; exact map_smul e c (x i) }
  continuous_toFun := continuous_pi fun i => e.continuous.comp (continuous_apply i)
  continuous_invFun := continuous_pi fun i => e.symm.continuous.comp (continuous_apply i)

end Change
end TensorWightman.QFT.JointVacuum
