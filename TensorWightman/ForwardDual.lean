module

public import TensorWightman.SpectralHalfspace

@[expose] public section

/-!
# The polar of the cone of allowed heights

Active suffix momenta are in the closed forward cone. An unrestricted
step forces its dual momentum to be zero. Boundary directions can be
tested by adding an arbitrarily small strictly admissible configuration.
-/

noncomputable section
open Set Function Filter Topology
open scoped Real InnerProductSpace RealInnerProductSpace

namespace TensorWightman.QFT.Forward
open Profile Tube Multi JointVacuum
open Scalar.TimeFirst (front)
open Last (futureSet spatial pos inner_split pos_future)

variable {n : ℕ} {J : Set (Fin n)} {p : Points n}

lemma future_of_all_inner (x : H4)
    (h : ∀ v ∈ futureSet, 0 ≤ ⟪x,v⟫_ℝ) : x ∈ futureSet := by
  let e : H4 := WithLp.toLp 2 ![0,0,0,1]
  have h0 : spatial e = 0 := by ext i; fin_cases i <;> rfl
  have he : e ∈ futureSet := by
    change ‖spatial e‖ ≤ (1:ℝ)
    rw [h0,norm_zero]
    exact zero_le_one
  have ht := h e he
  rw [inner_split,h0,inner_zero_right,zero_add,show e 3 = 1 from rfl,mul_one] at ht
  let v : H4 := WithLp.toLp 2 ![-x 0,-x 1,-x 2,‖spatial x‖]
  have hv : spatial v = -spatial x := by
    ext i
    fin_cases i <;> rfl
  have hu : v ∈ futureSet := by
    change ‖spatial v‖ ≤ ‖spatial x‖
    rw [hv,norm_neg]
  have hm := h v hu
  rw [inner_split,hv,inner_neg_right,real_inner_self_eq_norm_sq,
    show v 3 = ‖spatial x‖ from rfl] at hm
  change ‖spatial x‖ ≤ x 3
  by_contra! hlt
  nlinarith [mul_lt_mul_of_pos_right hlt (ht.trans_lt hlt)]

lemma steps_onto (v : Fin n → H4) :
    ∃ y : RealPoints n, ∀ i, front.symm (step y i) = v i := by
  obtain ⟨u,hu⟩ := (EuclideanStates.gapsMap n).surjective (fun i => pos.symm (v i))
  obtain ⟨y,rfl⟩ := (asFour n).surjective u
  change delta n (asFour n y) = _ at hu
  exact ⟨y,fun i => by rw [step_delta,hu,pos.apply_symm_apply]⟩

def Dual (J : Set (Fin n)) (p : Points n) := ∀ y ∈ Directions J, p ∈ halfspace y

lemma Dual.weak (h : Dual J p) {y : RealPoints n} (hy : Margin J 0 y) :
    p ∈ halfspace y := by
  obtain ⟨v,hv⟩ := directions_nonempty J
  have ht : Tendsto (fun t : ℝ => y + t • v) (𝓝[>] 0) (𝓝 y) := by
    simpa [ContinuousWithinAt] using! (continuous_const.add (continuous_id.smul
      continuous_const)).continuousWithinAt (x := 0) (s := Ioi (0:ℝ)) (f := fun t => y + t • v)
  have hc : Continuous (fun z => (height n z p).re) :=
    Complex.continuous_re.comp ((height n).continuous.clm_apply continuous_const)
  apply le_of_tendsto ((hc.tendsto y).comp ht)
  filter_upwards [self_mem_nhdsWithin] with t ht
  apply h
  exact fun i hi => lt_of_lt_of_le (add_pos_of_nonneg_of_pos (hy i hi)
    (directions_smul hv ht i hi)) (margin_add _ _ _)

lemma Dual.inner (h : Dual J p) (i : Fin n) (v : H4) (hv : i ∈ J → v ∈ futureSet) :
    0 ≤ ⟪pos (p i),v⟫_ℝ := by
  let w : Fin n → H4 := fun k => if k = i then v else 0
  obtain ⟨y,hy⟩ := steps_onto w
  have he (k : Fin n) (hk : k ∈ J) : w k ∈ futureSet := by
    by_cases hi : k = i
    · subst k
      simpa [w] using! hv hk
    rw [show w k = 0 from ite_eq_right hi]
    have h0 : spatial 0 = 0 := by ext j; fin_cases j <;> rfl
    change ‖spatial 0‖ ≤ (0:ℝ)
    rw [h0]
    rw [norm_zero]
  have hm : Margin J 0 y := by
    intro k hk
    change 0 ≤ front.symm (step y k) 3 - ‖spatial (front.symm (step y k))‖
    rw [hy]
    exact sub_nonneg.mpr (he k hk)
  have hh : (height n y p).re ≤ 0 := h.weak hm
  rw [height_re,neg_nonpos] at hh
  rw [Finset.sum_eq_single i] at hh
  · simpa only [hy,w,ite_eq_left rfl] using! hh
  · intro k _ hk
    rw [hy,show w k = 0 from ite_eq_right hk,inner_zero_right]
  · simp

theorem dual_iff : Dual J p ↔ p ∈ carrier J := by
  constructor
  · intro h
    refine ⟨fun i => (pos_future _).mp (future_of_all_inner _ fun v hv =>
      h.inner i v (fun _ => hv)),fun i hi => ?_⟩
    have he := h.inner i (-(pos (p i))) (fun e => (hi e).elim)
    rw [inner_neg_right,real_inner_self_eq_norm_sq] at he
    have hz : ‖pos (p i)‖ = 0 := by nlinarith
    exact pos.injective ((norm_eq_zero.mp hz).trans (map_zero pos).symm)
  intro h y hy
  obtain ⟨c,hc,_,hm⟩ := margin_exists hy
  exact (hm.damped hc p h).trans (neg_nonpos.mpr (mul_nonneg hc.le (norm_nonneg _)))

end TensorWightman.QFT.Forward
