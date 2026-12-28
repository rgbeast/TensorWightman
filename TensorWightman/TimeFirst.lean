module

public import TensorWightman.BasepointIntegral
public import TensorWightman.OrderedBlocks

@[expose] public section

/-!
# Four-dimensional tests in time-first coordinates

An explicit permutation relates a point `(time, x, y, z)` with the
time-last Hilbert space. We use the mostly positive metric on the
time-first side. All coordinate changes are continuous linear
equivalences. No other Lean development is imported.
-/

noncomputable section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.Scalar.TimeFirst
open Profile Tube JointVacuum

abbrev Point := Fin 4 → ℝ
abbrev Events (n : ℕ) := Fin n → Point
abbrev Test (n : ℕ) := SchwartzMap (Events n) ℂ
abbrev Form (n : ℕ) := Test n →L[ℂ] ℂ
abbrev Family := ∀ n, Form n

variable {n m : ℕ}

def front : H4 ≃L[ℝ] Point :=
  Wightman.ordered.trans (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ))

lemma front_apply (p : H4) : front p = ![p 3,p 0,p 1,p 2] := rfl
lemma back_apply (p : Point) : front.symm p = ![p 1,p 2,p 3,p 0] := rfl

lemma front_volume : MeasurePreserving front :=
  (PiLp.volume_preserving_ofLp (Fin 4)).comp ordered_volume

def chart (n : ℕ) : Positions n ≃L[ℝ] Events n := onEach front n

lemma chart_volume (n : ℕ) : MeasurePreserving (chart n) :=
  volume_preserving_pi (ι := Fin n) (α' := fun _ => H4) (β' := fun _ => Point)
    (f := fun _ => front) fun _ => front_volume

def transport (n : ℕ) : Test n ≃L[ℂ] JointTest n := changeVariables (chart n)

lemma transport_apply (f : Test n) (x : Positions n) : transport n f x = f (chart n x) := rfl
lemma transport_symm_apply (F : JointTest n) (x : Events n) :
    (transport n).symm F x = F ((chart n).symm x) := rfl

def spaceSq (x : Point) : ℝ := ∑ i : Fin 3, (x i.succ)^2
def square (x : Point) : ℝ := -(x 0)^2 + spaceSq x
def Future : Set Point := {x | square x ≤ 0 ∧ 0 ≤ x 0}

lemma space_front (x : H4) : spaceSq (front x) = ‖Last.spatial x‖^2 := by
  rw [spaceSq,Fin.sum_univ_three,Last.magnitude]
  change (x 0)^2 + (x 1)^2 + (x 2)^2 = _
  simp only [pow_two]

lemma square_front (x : H4) : square (front x) = -Last.square x := by
  rw [square,space_front,Last.square]
  change -(x 3)^2 + _ = _
  ring

lemma front_future (x : H4) : front x ∈ Future ↔ x ∈ Last.futureSet := by
  rw [Last.mem_future]
  change square (front x) ≤ 0 ∧ 0 ≤ x 3 ↔ _
  rw [square_front,neg_nonpos,and_comm]

lemma space_large {R : ℝ} (hr : 0 < R) (x : H4) :
    R^2 < spaceSq (front x) ↔ R < ‖Last.spatial x‖ := by
  rw [space_front]
  constructor
  · intro h
    nlinarith [norm_nonneg (Last.spatial x)]
  intro h
  exact pow_lt_pow_left₀ h hr.le (by decide)

def starTest (f : Test n) : Test n :=
  (transport n).symm (daggerTest _ (transport n f))

def tensorProduct (f : Test n) (g : Test m) : Test (n+m) :=
  (transport _).symm (JointVacuum.tensor (transport _ f) (transport _ g))

def conjTensorProduct (f : Test n) (g : Test m) : Test (n+m) :=
  tensorProduct (starTest f) g

theorem star_apply (f : Test n) (x : Events n) :
    starTest f x = conj (f (x ∘ Fin.rev)) := by
  rw [starTest,transport_symm_apply,dagger_apply,transport_apply]
  have he : chart n ((chart n).symm x ∘ Fin.rev) = x ∘ Fin.rev :=
    funext fun k => front.apply_symm_apply _
  rw [he]

theorem tensor_apply (f : Test n) (g : Test m) (x : Events (n+m)) :
    tensorProduct f g x = f (x ∘ Fin.castAdd m) * g (x ∘ Fin.natAdd n) := by
  rw [tensorProduct,transport_symm_apply,JointVacuum.tensor_apply,transport_apply,transport_apply]
  have he {k : ℕ} (i : Fin k → Fin (n+m)) :
      chart k ((chart (n+m)).symm x ∘ i) = x ∘ i := funext fun j => front.apply_symm_apply _
  rw [he,he]

theorem conj_tensor_apply (f : Test n) (g : Test m) (x : Events (n+m)) :
    conjTensorProduct f g x =
      conj (f (fun i => x (Fin.castAdd m (Fin.rev i)))) * g (x ∘ Fin.natAdd n) := by
  rw [conjTensorProduct,tensor_apply,star_apply]
  rfl

def partialSums (ξ : Events n) (k : Fin (n+1)) : Point :=
  ∑ j : Fin k.val, ξ ⟨j.val,by omega⟩

lemma partialSums_eq (ξ : Events n) (k : Fin (n+1)) :
    partialSums ξ k = ∑ j : Fin n with j.val < k.val, ξ j := by
  apply Finset.sum_bij (fun j _ => ⟨j.val,by omega⟩)
  · intro j _
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact j.isLt
  · intro i _ j _ h
    exact Fin.ext (congrArg (@Fin.val n) h)
  · intro j hj
    exact ⟨⟨j.val,(Finset.mem_filter.mp hj).2⟩,Finset.mem_univ _,rfl⟩
  · intro i _
    rfl

lemma chart_path (a : H4) (ξ : Positions n) :
    chart (n+1) (path a ξ) = fun k => front a + partialSums (chart n ξ) k := by
  funext k
  rw [partialSums_eq]
  change front (a + ∑ j : Fin n with j.val < k.val, ξ j) = _
  rw [map_add,map_sum]
  rfl

def diffReduction (n : ℕ) : Test (n+1) →L[ℂ] Test n :=
  (transport n).symm.toContinuousLinearMap.comp
    ((reduce n).comp (transport (n+1)).toContinuousLinearMap)

lemma transport_reduce (f : Test (n+1)) :
    transport n (diffReduction n f) = reduce n (transport (n+1) f) :=
  (transport n).apply_symm_apply _

theorem diffReduction_apply (f : Test (n+1)) (ξ : Events n) :
    diffReduction n f ξ = ∫ a : Point, f (fun k => a + partialSums ξ k) := by
  rw [← front_volume.integral_comp front.toHomeomorph.measurableEmbedding]
  obtain ⟨y,rfl⟩ := (chart n).surjective ξ
  rw [← transport_apply,transport_reduce,reduce_integral]
  apply integral_congr_ae
  filter_upwards with a
  rw [transport_apply,chart_path]

end TensorWightman.QFT.Scalar.TimeFirst
