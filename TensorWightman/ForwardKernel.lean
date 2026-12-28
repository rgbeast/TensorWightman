module

public import TensorWightman.ForwardCone
public import TensorWightman.PacketGrowth

@[expose] public section

/-!
# A holomorphic Fourier–Laplace kernel on the forward tube

Complex spacetime variables are absolute and time-first. The
construction works for one tempered distribution and a specified
carrier. No field realization or positivity enters the analytic
continuation or its boundary formula.
-/

noncomputable section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace RealInnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.Forward
open Profile Tube JointVacuum
open Scalar.TimeFirst (chart transport Test)

variable {n : ℕ} {J : Set (Fin n)} {T : Functional n}

def realPart (z : ComplexPoints n) : RealPoints n := fun k μ => (z k μ).re
def imagPart (z : ComplexPoints n) : RealPoints n := fun k μ => (z k μ).im
def point (x y : RealPoints n) : ComplexPoints n :=
  fun k μ => (x k μ : ℂ) + (y k μ : ℂ) * Complex.I

lemma real_point (x y : RealPoints n) : realPart (point x y) = x := by
  funext k μ
  simp [realPart,point]

lemma imag_point (x y : RealPoints n) : imagPart (point x y) = y := by
  funext k μ
  simp [imagPart,point]

lemma point_parts (z : ComplexPoints n) : point (realPart z) (imagPart z) = z := by
  funext k μ
  exact Complex.re_add_im _

lemma real_smul (c : ℂ) (z : ComplexPoints n) :
    realPart (c • z) = c.re • realPart z - c.im • imagPart z :=
  funext fun _ => funext fun _ => Complex.mul_re _ _

lemma imag_smul (c : ℂ) (z : ComplexPoints n) :
    imagPart (c • z) = c.re • imagPart z + c.im • realPart z :=
  funext fun _ => funext fun _ => Complex.mul_im _ _

lemma real_continuous (n : ℕ) : Continuous (@realPart n) := by unfold realPart; fun_prop
lemma imag_continuous (n : ℕ) : Continuous (@imagPart n) := by unfold imagPart; fun_prop

lemma point_norm (x y : RealPoints n) : ‖point x y‖ ≤ ‖x‖ + ‖y‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro k
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro μ
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Complex.norm_I,mul_one]
  exact add_le_add ((norm_le_pi_norm _ μ).trans (norm_le_pi_norm _ k))
    ((norm_le_pi_norm _ μ).trans (norm_le_pi_norm _ k))

def complexPhase (n : ℕ) : ComplexPoints n →L[ℂ] Residual.Form (Points n) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => phase n (realPart z) + Complex.I • phase n (imagPart z)
    map_add' := by
      intro z w
      have he : realPart (z+w) = realPart z + realPart w := rfl
      have hi : imagPart (z+w) = imagPart z + imagPart w := rfl
      simp only [he,hi,map_add,smul_add]
      abel
    map_smul' := by
      intro c z
      apply ContinuousLinearMap.ext
      intro p
      simp only [real_smul,imag_smul,map_sub,map_add,_root_.map_smul,
        smul_apply,add_apply,sub_apply,
        Complex.real_smul,smul_eq_mul,RingHom.id_apply]
      have h := Complex.re_add_im c
      conv_rhs => lhs; rw [← h]
      ring_nf
      simp only [Complex.I_sq]
      ring }

lemma complexPhase_point (x y : RealPoints n) :
    complexPhase n (point x y) = height n y + phase n x := by
  change phase n (realPart _) + Complex.I • phase n (imagPart _) = _
  rw [real_point,imag_point,add_comm]
  rfl

lemma complexPhase_re (z : ComplexPoints n) (p : Points n) :
    (complexPhase n z p).re = (height n (imagPart z) p).re := by
  have h := complexPhase_point (realPart z) (imagPart z)
  rw [point_parts] at h
  rw [h,add_apply,Complex.add_re,phase_pure,add_zero]

lemma damped_phase {z : ComplexPoints n} {c : ℝ}
    (h : Residual.Damped (carrier J) c (height n (imagPart z))) :
    Residual.Damped (carrier J) c (complexPhase n z) := by
  intro p hp
  rw [complexPhase_re]
  exact h p hp

def domain (J : Set (Fin n)) := imagPart ⁻¹' Directions J

theorem domain_open (J : Set (Fin n)) : IsOpen (domain J) :=
  (directions_open J).preimage (imag_continuous n)

theorem phase_interior {z : ComplexPoints n} (hz : z ∈ domain J) :
    complexPhase n z ∈ Residual.interior (carrier J) := by
  obtain ⟨c,hc,h⟩ := height_interior (show imagPart z ∈ Directions J from hz)
  exact ⟨c,hc,damped_phase h⟩

def kernel (J : Set (Fin n)) (T : Functional n) (z : ComplexPoints n) : ℂ :=
  relative T (Residual.packet (carrier J) (complexPhase n z))

theorem kernel_analytic (J : Set (Fin n)) (T : Functional n) :
    AnalyticOnNhd ℂ (kernel J T) (domain J) :=
  fun z hz => (Joint.analytic (relative T) _ (phase_interior hz)).comp ((complexPhase n).analyticAt z)

theorem kernel_holomorphic (J : Set (Fin n)) (T : Functional n) :
    DifferentiableOn ℂ (kernel J T) (domain J) :=
  (kernel_analytic J T).differentiableOn

theorem transform_phase (f : Test n) (p : Points n) :
    (∫ x, f x * Complex.exp (phase n x p)) = toRelative (transport n f) p := by
  rw [← transform_relative,← (Scalar.TimeFirst.chart_volume n).integral_comp
    (chart n).toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with x
  change f _ * Complex.exp (plane n ((chart n).symm (chart n x)) p) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl

lemma kernel_ray (J : Set (Fin n)) (T : Functional n) (x y : RealPoints n) (s : ℝ) :
    kernel J T (point x (s • y)) =
      relative T (Residual.packet (carrier J) (s • height n y + phase n x)) := by
  rw [kernel,complexPhase_point,_root_.map_smul]

theorem Supported.boundary (h : Supported J T) (f : Test n) {y : RealPoints n}
    (hy : y ∈ Directions J) :
    Tendsto (fun s : ℝ => ∫ x, kernel J T (point x (s • y)) * f x)
      (𝓝[>] 0) (𝓝 (T (transport n f))) := by
  have ht := Boundary.weak_limit volume f (height_interior hy) phase_pure
    (transform_phase f) (relative T) h (carrier_closed _)
  rw [relative_read] at ht
  simpa only [kernel_ray,mul_comm] using! ht

end TensorWightman.QFT.Forward
