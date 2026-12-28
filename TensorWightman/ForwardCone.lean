module

public import TensorWightman.TimeFirst
public import TensorWightman.Energy
public import TensorWightman.VacuumSlice

@[expose] public section

/-!
# Forward cones and damping in time-first coordinates

The active coordinates are the suffix momenta allowed to be nonzero.
Ordinary positive energy uses all of them. Conservation makes the
first coordinate zero, so only differences after the basepoint need
a strictly future imaginary part.
-/

noncomputable section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace RealInnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.Forward
open Profile Tube Multi JointVacuum
open Scalar.TimeFirst (Point chart front square square_front)
open Wightman.System (lower)

abbrev RealPoints (n : ℕ) := Fin n → Point
abbrev ComplexPoints (n : ℕ) := Fin n → Fin 4 → ℂ

variable {n : ℕ} {T : Functional n} {J : Set (Fin n)}

def afterFirst (n : ℕ) : Set (Fin n) := {i | i.val ≠ 0}

def carrier (J : Set (Fin n)) : Set (Points n) :=
  causal n ∩ {p | ∀ i, i ∉ J → p i = 0}

lemma carrier_closed (J : Set (Fin n)) : IsClosed (carrier J) := by
  apply (causal_closed _).inter
  simp only [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply i) continuous_const

lemma carrier_all (n : ℕ) : carrier (univ : Set (Fin n)) = causal n :=
  Set.ext fun _ => ⟨fun h => h.1,fun h => ⟨h,fun _ hn => (hn (mem_univ _)).elim⟩⟩

def Supported (J : Set (Fin n)) (T : Functional n) : Prop :=
  Carriers.OnCompact (carrier J) (relative T)

lemma full_support (h : TailSupport T) : Supported univ T := by
  rw [Supported,carrier_all]
  exact h.lowered

lemma conserved_support (h : Carriers.OnCompact (conservedCone n)
    (T.comp (toPosition n).toContinuousLinearMap)) : Supported (afterFirst n) T := by
  intro F hc hz
  let e := (Lists.gaps n).trans (lower n)
  refine h (Lists.pull n (Wightman.System.flip n F)) (hc.comp_homeomorph e.toHomeomorph) ?_
  intro p hp
  have he : e p ∈ carrier (afterFirst n) := by
    refine ⟨fun i => Corr.down_future (hp.2 i) 0,?_⟩
    intro i hi
    have h0 : i.val = 0 := Classical.byContradiction hi
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      have hi' : i = 0 := Fin.ext h0
      subst i
      change ((Lists.sums p 0).1,-(Lists.sums p 0).2) = (0 : Four)
      rw [Lists.sums_zero,hp.1]
      simp
  exact (hz _ he).comp_tendsto (e.continuous.tendsto p)

def step (y : RealPoints n) (i : Fin n) : Point :=
  y i - if h : i.val = 0 then 0 else y ⟨i.val-1,by omega⟩

def margin (y : RealPoints n) (i : Fin n) : ℝ :=
  step y i 0 - ‖Last.spatial (front.symm (step y i))‖

def Directions (J : Set (Fin n)) : Set (RealPoints n) :=
  {y | ∀ i ∈ J, 0 < margin y i}

def Margin (J : Set (Fin n)) (c : ℝ) (y : RealPoints n) : Prop :=
  ∀ i ∈ J, c ≤ margin y i

lemma margin_iff (y : RealPoints n) (i : Fin n) :
    0 < margin y i ↔ 0 < step y i 0 ∧ square (step y i) < 0 := by
  have he := square_front (front.symm (step y i))
  rw [front.apply_symm_apply,Last.square] at he
  have ht : front.symm (step y i) 3 = step y i 0 := rfl
  rw [ht] at he
  rw [margin,he]
  constructor
  · intro h
    have hs := sub_pos.mp h
    have hn := norm_nonneg (Last.spatial (front.symm (step y i)))
    exact ⟨hn.trans_lt hs,neg_neg_of_pos (sub_pos.mpr (pow_lt_pow_left₀ hs hn (by decide)))⟩
  rintro ⟨ha,hb⟩
  nlinarith [norm_nonneg (Last.spatial (front.symm (step y i)))]

theorem directions_iff (y : RealPoints n) :
    y ∈ Directions J ↔ ∀ i ∈ J, 0 < step y i 0 ∧ square (step y i) < 0 := by
  simp only [Directions,mem_ofPred_eq,margin_iff]

lemma margin_continuous (i : Fin n) : Continuous (fun y : RealPoints n => margin y i) := by
  have he : Continuous (fun y : RealPoints n => step y i) := by
    apply (continuous_apply i).sub
    by_cases h : i.val = 0
    · simp only [dite_eq_left h]
      exact continuous_const
    simp only [dite_eq_right h]
    exact continuous_apply _
  exact ((continuous_apply 0).comp he).sub
    (Cluster.spaceMap.continuous.comp (front.symm.continuous.comp he)).norm

theorem directions_open (J : Set (Fin n)) : IsOpen (Directions J) := by
  simp only [Directions,ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
    isOpen_lt continuous_const (margin_continuous i)

lemma margin_exists {y : RealPoints n} (hy : y ∈ Directions J) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ Margin J c y := by
  have hp : ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c := self_mem_nhdsWithin
  have ht : ∀ᶠ c : ℝ in 𝓝 0, c ≤ 1 := ge_mem_nhds zero_lt_one
  have he : ∀ᶠ c : ℝ in 𝓝 0, Margin J c y := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro hi
    exact ge_mem_nhds (hy i hi)
  exact (hp.and (eventually_nhdsWithin_of_eventually_nhds (ht.and he))).exists

def asFour (n : ℕ) := (chart n).symm.trans (realPoints n)

lemma step_delta (y : RealPoints n) (i : Fin n) :
    front.symm (step y i) = Last.pos (delta n (asFour n y) i) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    change _ = Last.pos (jump _ i)
    have he (j : Fin (n+1)) : Last.pos (asFour _ y j) = front.symm (y j) :=
      Last.pos.apply_symm_apply _
    cases i using Fin.cases with
    | zero =>
      rw [jump_zero,he]
      change front.symm (y 0 - 0) = front.symm (y 0)
      rw [sub_zero]
    | succ i =>
      rw [jump_succ,map_sub,he,he,step,dite_eq_right (show i.succ.val ≠ 0 by simp),map_sub]
      rfl

/-- The imaginary linear form appearing in the test Fourier integral. -/
def phase (n : ℕ) := (plane n).comp (chart n).symm.toContinuousLinearMap

lemma phase_pure (y : RealPoints n) (p : Points n) : (phase n y p).re = 0 :=
  plane_pure _ _

lemma inner_four (p q : Four) :
    ⟪Last.pos p, Last.pos q⟫_ℝ = q.1 * p.1 + Pairing.dot q.2 p.2 := by
  rw [Last.pairing]
  change mink q (p.1,-p.2.1,-p.2.2.1,-p.2.2.2) = _
  simp only [mink,Pairing.dot]
  ring

lemma phase_im (y : RealPoints n) (p : Points n) :
    (phase n y p).im = ∑ i, ⟪Last.pos (p i),front.symm (step y i)⟫_ℝ := by
  change (realWave n (asFour n y) p).im = _
  rw [phase_formula]
  simp only [Complex.mul_im,Complex.I_im,Complex.I_re,Complex.ofReal_re,mul_one,
    mul_zero,add_zero,step_delta,inner_four,Finset.sum_add_distrib]
  rfl

def height (n : ℕ) : RealPoints n →L[ℝ] Residual.Form (Points n) := Complex.I • phase n

lemma height_re (y : RealPoints n) (p : Points n) :
    (height n y p).re = -(∑ i, ⟪Last.pos (p i),front.symm (step y i)⟫_ℝ) := by
  change (Complex.I * phase n y p).re = _
  rw [Complex.mul_re,phase_im]
  simp

lemma causal_norm {p : Points n} (h : p ∈ causal n) :
    ‖p‖ ≤ ∑ i, (p i).1 := by
  have he (i : Fin n) : 0 ≤ (p i).1 := (h i).1
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun i _ => he i))).mpr
  intro i
  rw [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg (he i),max_eq_left (causal_sub _ h i)]
  exact Finset.single_le_sum (f := fun j => (p j).1) (fun j _ => he j) (Finset.mem_univ i)

lemma Margin.damped {y : RealPoints n} {c : ℝ} (h : Margin J c y) (hc : 0 < c) :
    Residual.Damped (carrier J) c (height n y) := by
  intro p hp
  rw [height_re,neg_le_neg_iff]
  apply (mul_le_mul_of_nonneg_left (causal_norm hp.1) hc.le).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i ∈ J
  · have he := Last.inner_lower ((Last.pos_future _).mpr (hp.1 i)) (front.symm (step y i))
    apply le_trans _ he
    rw [mul_comm c]
    exact mul_le_mul_of_nonneg_left (h i hi) (hp.1 i).1
  rw [hp.2 i hi,map_zero,inner_zero_left]
  exact (mul_zero c).le

theorem height_interior {y : RealPoints n} (hy : y ∈ Directions J) :
    height n y ∈ Residual.interior (carrier J) := by
  obtain ⟨c,hc,_,h⟩ := margin_exists hy
  exact ⟨c,hc,h.damped hc⟩

end TensorWightman.QFT.Forward
