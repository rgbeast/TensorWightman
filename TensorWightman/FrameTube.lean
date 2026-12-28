module

public import TensorWightman.TimeFirstLorentz
public import TensorWightman.ForwardDomain

@[expose] public section

/-!
# Complex action of real proper orthochronous frames

The affine action has unit real Jacobian. Its imaginary part is the
homogeneous action and preserves every cone of admissible heights.
-/

noncomputable section
open Set Function Filter Topology Matrix MeasureTheory
open scoped Real

namespace TensorWightman.QFT.Forward
open Profile Tube JointVacuum Reconstruction
open Scalar.TimeFirst (Point Test front front_volume chart transport matrix matrix_action
  square square_front front_future)

variable {n : ℕ} {J : Set (Fin n)}

def homogeneous (g : Frame) : Point ≃L[ℝ] Point :=
  front.symm.trans (g.inverseLinear.symm.trans front)

lemma homogeneous_apply (g : Frame) (x : Point) :
    homogeneous g x = front (g.lin.val.val (front.symm x)) := rfl

theorem homogeneous_volume (g : Frame) : MeasurePreserving (homogeneous g) := by
  have hm : MeasurePreserving g.lin.val.val := by
    refine ⟨g.lin.val.val.continuous.measurable,?_⟩
    have hd := g.lin.property.1
    change Measure.map g.lin.val.val.toLinearMap volume = volume
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (hd.trans_ne one_ne_zero),hd]
    simp
  have hs : MeasurePreserving front.symm :=
    MeasurePreserving.symm front.toHomeomorph.toMeasurableEquiv front_volume
  exact front_volume.comp (hm.comp hs)

theorem homogeneous_time (g : Frame) {x : Point} (ht : 0 < x 0) (hx : square x < 0) :
    0 < homogeneous g x 0 ∧ square (homogeneous g x) < 0 := by
  let p := front.symm x
  have hf : p ∈ Last.futureSet := (front_future p).mp (by
    rw [show front p = x from front.apply_symm_apply x]
    exact ⟨hx.le,ht.le⟩)
  have hh := (g.lin.property.2.2 p).mpr hf
  have hp := (Last.mem_future _).mp hh
  have he : square (homogeneous g x) = square x := by
    rw [homogeneous_apply,square_front,g.lin.property.2.1,← square_front,front.apply_symm_apply]
  refine ⟨?_,he.trans_lt hx⟩
  change 0 < g.lin.val.val p 3
  by_contra! h
  have hz := le_antisymm h hp.1
  have hk : square (front (g.lin.val.val p)) < 0 := he.trans_lt hx
  rw [square_front,Last.square,hz] at hk
  nlinarith [sq_nonneg ‖Last.spatial (g.lin.val.val p)‖]

def linearPart (g : Frame) (n : ℕ) := onEach (homogeneous g) n

lemma linear_step (g : Frame) (y : RealPoints n) (i : Fin n) :
    step (linearPart g n y) i = homogeneous g (step y i) := by
  by_cases hi : i.val = 0
  · simp only [step,dite_eq_left hi,sub_zero]; rfl
  simp only [step,dite_eq_right hi,map_sub]
  rfl

theorem linear_directions (g : Frame) {y : RealPoints n} (hy : y ∈ Directions J) :
    linearPart g n y ∈ Directions J := by
  rw [directions_iff] at hy ⊢
  intro i hi
  rw [linear_step]
  exact homogeneous_time g (hy i hi).1 (hy i hi).2

lemma linear_volume (g : Frame) (n : ℕ) : MeasurePreserving (linearPart g n) :=
  volume_preserving_pi (ι := Fin n) (α' := fun _ => Point) (β' := fun _ => Point)
    (f := fun _ => homogeneous g) fun _ => homogeneous_volume g

def affine (g : Frame) (x : RealPoints n) : RealPoints n :=
  linearPart g n x + fun _ => front g.offset

theorem affine_volume (g : Frame) (n : ℕ) : MeasurePreserving (@affine n g) :=
  (measurePreserving_add_right volume (fun _ => front g.offset)).comp (linear_volume g n)

lemma affine_integral (g : Frame) (f : RealPoints n → ℂ) :
    (∫ x, f (affine g x)) = ∫ x, f x := by
  exact ((linear_volume g n).integral_comp (linearPart g n).toHomeomorph.measurableEmbedding
    (fun x => f (x + fun _ => front g.offset))).trans (integral_add_right_eq_self f _)

lemma affine_pull (g : Frame) (f : Test n) (x : RealPoints n) :
    (transport n).symm (act n g (transport n f)) (affine g x) = f x := by
  change f (fun i => front ((g.lin.val⁻¹).val
    (front.symm (front (g.lin.val.val (front.symm (x i))) + front g.offset) - g.offset))) = _
  apply congrArg f
  funext i
  rw [map_add,front.symm_apply_apply,front.symm_apply_apply,add_sub_cancel_right,
    Frame.undo',front.apply_symm_apply]

def frameMap (g : Frame) (z : ComplexPoints n) : ComplexPoints n :=
  fun i μ => (∑ ν, (matrix g.lin μ ν : ℂ) * z i ν) + (front g.offset μ : ℂ)

theorem frame_differentiable (g : Frame) (n : ℕ) : Differentiable ℂ (@frameMap n g) := by
  unfold frameMap
  fun_prop

lemma frame_point (g : Frame) (x y : RealPoints n) :
    frameMap g (point x y) = point (affine g x) (linearPart g n y) := by
  have h (a : RealPoints n) (i : Fin n) :
      linearPart g n a i = matrix g.lin *ᵥ a i := by
    simpa only [front.apply_symm_apply] using! (matrix_action g.lin (front.symm (a i))).symm
  funext i μ
  simp only [frameMap,point,affine,Pi.add_apply,h,mulVec,dotProduct,
    Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_mul,mul_add,Finset.sum_add_distrib,
    ← mul_assoc,← Finset.sum_mul]
  ring

theorem frame_domain (g : Frame) : MapsTo (@frameMap n g) (domain J) (domain J) := by
  intro z hz
  rw [← point_parts z,frame_point]
  exact point_mem _ (linear_directions g hz)

end TensorWightman.QFT.Forward
