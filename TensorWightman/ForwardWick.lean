module

public import TensorWightman.ForwardTranslation

@[expose] public section

/-!
# The Wick slice of the same forward kernel

At ordered Euclidean configurations the holomorphic kernel on the
difference tube evaluates to the anchored Laplace transform used in
reflection and finite-order identification. No new analytic choice
is made when the first time is nonpositive.
-/

noncomputable section
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.Forward
open Profile Tube Multi JointVacuum
open Scalar.TimeFirst (front)
open Last (pos)

variable {n : ℕ} {T : Functional n} {J : Set (Fin n)}

def wick (x : Points n) : ComplexPoints n :=
  point ((asFour n).symm (places n x)) ((asFour n).symm (times n x))

def wickPoint (u : Four) : Fin 4 → ℂ :=
  ![Complex.I * (u.1 : ℂ),(u.2.1 : ℂ),(u.2.2.1 : ℂ),(u.2.2.2 : ℂ)]

lemma wick_apply (x : Points n) (i : Fin n) : wick x i = wickPoint (x i) := by
  funext μ
  fin_cases μ
  · change (↑(0:ℝ) : ℂ) + (x i).1 * Complex.I = Complex.I * (x i).1
    simp [mul_comm]
  · change (↑(x i).2.1 : ℂ) + (↑(0:ℝ) : ℂ) * Complex.I = (↑(x i).2.1 : ℂ)
    simp
  · change (↑(x i).2.2.1 : ℂ) + (↑(0:ℝ) : ℂ) * Complex.I = (↑(x i).2.2.1 : ℂ)
    simp
  · change (↑(x i).2.2.2 : ℂ) + (↑(0:ℝ) : ℂ) * Complex.I = (↑(x i).2.2.2 : ℂ)
    simp

lemma wick_shift (x : Points n) (a : Four) :
    wick (fun i => x i + a) = shift (wick x) (wickPoint a) := by
  funext i
  change wick _ i = wick x i + wickPoint a
  rw [wick_apply,wick_apply]
  funext μ
  fin_cases μ <;> simp [wickPoint,mul_add]

lemma phase_four (x : Points n) : phase n ((asFour n).symm x) = realWave n x := by
  change realWave n (asFour n ((asFour n).symm x)) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

lemma wick_phase (x : Points n) :
    complexPhase n (wick x) = Cone.exponent n (delta n x) := by
  rw [wick,complexPhase_point]
  change Complex.I • phase n ((asFour n).symm (times n x)) +
    phase n ((asFour n).symm (places n x)) = _
  rw [phase_four,phase_four]
  have ep : places n (times n x) = 0 := rfl
  have et : times n (places n x) = 0 := rfl
  have hp : places n (places n x) = places n x := rfl
  have ht : times n (times n x) = times n x := rfl
  have ex : Cone.exponent n (delta n x) =
      Cone.exponent n (delta n (places n x)) + Cone.exponent n (delta n (times n x)) := by
    rw [← map_add,← map_add,split_points]
  simp only [realWave,add_apply,ContinuousLinearMap.comp_apply,
    smul_apply,ep,et,hp,ht,map_zero,zero_add,
    smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]
  rw [add_comm]
  have hz : -Complex.I • (0 : Residual.Form (Points n)) = 0 := by
    ext1 p
    exact mul_zero (-Complex.I)
  erw [hz,add_zero,← ex]

lemma wick_margin (x : Points n) (i : Fin n) :
    margin (imagPart (wick x)) i = (delta n x i).1 := by
  rw [wick,imag_point,margin]
  let y := (asFour n).symm (times n x)
  have he : front.symm (step y i) = pos (delta n (times n x) i) := by
    rw [step_delta]
    dsimp only [y]
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have hs : Last.spatial (front.symm (step y i)) = 0 := by
    rw [he]
    obtain hh := delta_time x i
    have hu : delta n (times n x) i = ((delta n (times n x) i).1,0) := Prod.ext rfl hh
    rw [hu]
    ext j
    fin_cases j <;> rfl
  have ht : step y i 0 = (delta n (times n x) i).1 := congrArg (fun v : H4 => v 3) he
  rw [hs,norm_zero,sub_zero,ht]
  have hm := congrArg (fun z : Points n => (delta n z i).1) (split_points x)
  simpa only [map_add,Pi.add_apply,Prod.fst_add,delta_place,zero_add] using! hm

lemma wick_domain {x : Points n} (hx : x ∈ chamber n) (J : Set (Fin n)) :
    wick x ∈ domain J := by
  intro i _
  rw [wick_margin]
  exact hx i

lemma wick_ordered {x : Points n} (hx : ordered x) : wick x ∈ domain (afterFirst n) := by
  obtain ⟨a,ha⟩ := shift_to_chamber hx
  have h := wick_domain ha (afterFirst n)
  rw [wick_shift,shift_domain] at h
  exact h

theorem Supported.wick_value (h : Supported J T) {x : Points n} (hx : x ∈ chamber n) :
    kernel J T (wick x) = euclidean T x := by
  apply germ_eq h (carrier_closed J)
  intro p hp
  have he := phase_interior (wick_domain hx J)
  rw [wick_phase] at he
  rw [wick_phase]
  exact (Residual.packet_near he hp).trans
    (Residual.packet_near (Cone.damping hx) (causal_sub n hp.1)).symm

theorem wick_anchored (h : ShiftInvariant T) (hs : TailSupport T)
    {x : Points n} (hx : ordered x) :
    kernel (afterFirst n) T (wick x) = anchored T x := by
  obtain ⟨a,ha⟩ := shift_to_chamber hx
  let y := fun i => x i + a
  have he : kernel (afterFirst n) T (wick y) = kernel (afterFirst n) T (wick x) :=
    (congrArg (kernel (afterFirst n) T) (wick_shift x a)).trans
      (kernel_shift h hs (wick_ordered hx) _)
  have hk : Supported (afterFirst n) T := by
    cases n with
    | zero =>
      rw [show afterFirst 0 = univ from Set.ext fun i => Fin.elim0 i]
      exact full_support hs
    | succ n => exact conserved_support (h.conserved_iff.mpr hs.reduced_support)
  rw [← he,hk.wick_value ha,h.anchor hs ha]
  change QFT.value (relative T) (gaps unitTime (fun i => x i + a)) = _
  rw [gaps_shift]
  rfl

end TensorWightman.QFT.Forward
