module

public import TensorWightman.Evaluation
public import TensorWightman.Cross
public import TensorWightman.Packets

@[expose] public section

/-!
# Joint spacetime transformations

The group acts on every coordinate by the same affine transformation.
Permutations act by pullback along their inverse. The transformations
below are continuous endomorphisms of the joint Schwartz space.
-/

noncomputable section

open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.JointVacuum
open Profile Tube Wightman Reconstruction
open Corr (SpaceTest)

variable {n : ℕ}

section Translation
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma shift_growth (a : X) : HasTemperateGrowth (fun x : X => x - a) := by
  have hd : fderiv ℝ (fun x : X => x - a) = fun _ => ContinuousLinearMap.id ℝ X := by
    funext x
    rw [fderiv_sub_const]
    exact fderiv_id
  apply HasTemperateGrowth.of_fderiv _ (differentiable_id.sub_const a)
    (k := 1) (C := 1 + ‖a‖)
  · intro x
    rw [pow_one]
    exact (norm_sub_le x a).trans (by nlinarith [norm_nonneg a,norm_nonneg x])
  · change HasTemperateGrowth (fderiv ℝ (fun x : X => x-a))
    rw [hd]
    exact HasTemperateGrowth.const _

def translateTest (a : X) : SchwartzMap X ℂ →L[ℂ] SchwartzMap X ℂ :=
  SchwartzMap.compCLM ℂ (shift_growth a) (by
    refine ⟨1,1 + ‖a‖,fun x => ?_⟩
    rw [pow_one]
    have h := norm_add_le (x-a) a
    rw [sub_add_cancel] at h
    nlinarith [norm_nonneg a,norm_nonneg (x-a)])

lemma translateTest_apply (a : X) (F : SchwartzMap X ℂ) (x : X) :
    translateTest a F x = F (x-a) := rfl

end Translation

def translate (n : ℕ) (a : H4) : JointTest n →L[ℂ] JointTest n :=
  translateTest (fun _ => a)

lemma translate_apply (a : H4) (F : JointTest n) (x : Positions n) :
    translate n a F x = F (fun i => x i - a) := rfl

lemma translate_product (a : H4) (f : Fin n → SpaceTest) :
    translate n a (product f) = product (shiftTest a ∘ f) := by
  apply SchwartzMap.ext
  intro x
  simp only [translate_apply,product_apply,comp_apply,shift_value]

/-- The Fourier multiplier of a simultaneous translation for any joint test. -/
lemma translate_momentum (a : H4) (F : JointTest n) :
    toMomentum n (translate n a F) = oscillate (total n) (toMomentum n F) a := by
  apply SchwartzMap.ext
  intro p
  let T := (TensorWightman.pointEvaluation p).comp (toMomentum n).toContinuousLinearMap
  have he : T.comp (translate n a) = Last.wave a (total n p) • T := by
    apply product_ext
    intro f
    change toMomentum n (translate n a (product f)) p =
      Last.wave a (total n p) * toMomentum n (product f) p
    rw [translate_product,product_momentum,product_momentum,← oscillate_elementary,oscillate_apply]
  rw [oscillate_apply]
  exact DFunLike.congr_fun he F

def act (n : ℕ) (g : Frame) : JointTest n →L[ℂ] JointTest n :=
  (translate n g.offset).comp (changeVariables (onEach g.inverseLinear n)).toContinuousLinearMap

lemma act_apply (g : Frame) (F : JointTest n) (x : Positions n) :
    act n g F x = F (fun i => (g.lin.val⁻¹).val (x i - g.offset)) := rfl

lemma act_product (g : Frame) (f : Fin n → SpaceTest) :
    act n g (product f) = product (g.onTest ∘ f) := by
  apply SchwartzMap.ext
  intro x
  simp only [act_apply,product_apply,comp_apply,Frame.pullback]

lemma act_translate (a : H4) (F : JointTest n) : act n (Frame.move a) F = translate n a F := by
  apply SchwartzMap.ext
  intro x
  rw [act_apply,translate_apply]
  rfl

def reorder (σ : Equiv.Perm (Fin n)) : Positions n ≃L[ℝ] Positions n :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x => x ∘ σ.symm
    invFun := fun x => x ∘ σ
    left_inv := fun _ => funext fun _ => by simp
    right_inv := fun _ => funext fun _ => by simp
    map_add' := by intro x y; rfl
    map_smul' := by intro c x; rfl }

def permute (σ : Equiv.Perm (Fin n)) := (changeVariables (reorder σ)).toContinuousLinearMap

lemma permute_apply (σ : Equiv.Perm (Fin n)) (F : JointTest n) (x : Positions n) :
    permute σ F x = F (x ∘ σ.symm) := rfl

lemma permute_product (σ : Equiv.Perm (Fin n)) (f : Fin n → SpaceTest) :
    permute σ (product f) = product (f ∘ σ) := by
  apply SchwartzMap.ext
  intro x
  rw [permute_apply,product_apply,product_apply]
  rw [← Equiv.prod_comp σ (fun i => f i ((x ∘ σ.symm) i))]
  simp

end TensorWightman.QFT.JointVacuum
