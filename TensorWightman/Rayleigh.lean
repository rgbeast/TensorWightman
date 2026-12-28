module

public import TensorWightman.Energy

@[expose] public section

/-!
# Spectral intervals and lower bounds on the physical generator

For any future timelike direction the empty interval condition for
the joint spectral measure equals a quadratic-form lower bound on the
generator domain orthogonal to the vacuum. The converse tests the bound
on the spectral projection of the open interval itself.
-/

noncomputable section
open MeasureTheory Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate ENNReal

namespace TensorWightman.QFT.Last
open Profile

def band (v : H4) (b : ℝ) := {p | (frequency v p).re ∈ Ioo 0 b}

lemma band_open (v : H4) (b : ℝ) : IsOpen (band v b) :=
  isOpen_Ioo.preimage (Complex.continuous_re.comp (frequency_continuous v))

namespace Data

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (d : Data E) {u y : E} {v : H4} {b : ℝ}

lemma total_weight (u : E) : (d.J.diagonal u univ).toReal = ‖u‖^2 := by
  apply Complex.ofReal_injective
  rw [d.J.diagonalIdentity _ MeasurableSet.univ,d.J.univ,ContinuousLinearMap.id_apply,
    Complex.ofReal_pow]
  exact inner_self_eq_norm_sq_to_K _

lemma integral_scalar (u : E) (b : ℝ) :
    (∫ _ : H4, b ∂(d.J.diagonal u)) = b * ‖u‖^2 := by
  rw [integral_const,Measure.real,d.total_weight,smul_eq_mul,mul_comm]

lemma ae_projection {S : Set H4} (hs : MeasurableSet S) (w : E) :
    ∀ᵐ p ∂(d.J.diagonal (d.J.projection S w)), p ∈ S := by
  rw [ae_iff]
  apply (Wightman.FieldsOn.null_projection d hs.compl _).mpr
  rw [← ContinuousLinearMap.comp_apply,d.J.intersection _ _ hs.compl hs,
    compl_inter_self,d.J.empty]
  rfl

lemma ae_excited (u : E) :
    (∀ᵐ p ∂(d.J.diagonal u), p ≠ 0) ↔ ⟪d.o.Ω,u⟫_ℂ = 0 := by
  rw [ae_iff,show {p : H4 | ¬ p ≠ 0} = {0} by ext; simp,
    Wightman.FieldsOn.null_projection d Cluster.origin,d.vacuum_projection,d.o.project,
    smul_eq_zero]
  have hn : d.o.Ω ≠ 0 := norm_ne_zero_iff.mp (by rw [d.o.unit]; exact one_ne_zero)
  exact or_iff_left hn

lemma ae_lower (hv : ‖spatial v‖ < v 3) (he : d.J.projection (band v b) = 0)
    (hu : ⟪d.o.Ω,u⟫_ℂ = 0) : ∀ᵐ p ∂(d.J.diagonal u), b ≤ (frequency v p).re := by
  have hz : ∀ᵐ p ∂(d.J.diagonal u), p ∉ band v b := by
    rw [ae_iff,show {p : H4 | ¬ p ∉ band v b} = band v b by ext; simp]
    exact (Wightman.FieldsOn.null_projection d (band_open v b).measurableSet u).mpr
      (by rw [he]; rfl)
  filter_upwards [d.ae_future u,(d.ae_excited u).mpr hu,hz] with p hp hne hp'
  have ht : 0 < (frequency v p).re := lt_of_le_of_ne (frequency_positive hp hv.le)
    (fun h => hne (zero_of_frequency hp hv h.symm))
  exact le_of_not_gt fun hl => hp' ⟨ht,hl⟩

lemma form_finite (hy : (u,y) ∈ (d.generator v).graph) :
    Integrable (fun p => (frequency v p).re) (d.J.diagonal u) :=
  ((d.finite_moment hy).integrable (by norm_num)).re

def LowerBound (v : H4) (b : ℝ) : Prop :=
  ∀ u y, (u,y) ∈ (d.generator v).graph → ⟪d.o.Ω,u⟫_ℂ = 0 → b * ‖u‖^2 ≤ (⟪u,y⟫_ℂ).re

theorem lower_of_band (hv : ‖spatial v‖ < v 3) (he : d.J.projection (band v b) = 0) :
    d.LowerBound v b := by
  intro u y hy hu
  rw [d.form_integral hy,← d.integral_scalar]
  exact integral_mono_ae (integrable_const _) (d.form_finite hy) (d.ae_lower hv he hu)

lemma band_domain (v : H4) (b : ℝ) (w : E) :
    d.J.projection (band v b) w ∈ (d.generator v).domain := by
  rw [d.domain_iff]
  refine MemLp.of_bound (frequency_continuous v).aestronglyMeasurable b ?_
  filter_upwards [d.ae_projection (band_open v b).measurableSet w] with p hp
  change 0 < ⟪p,v⟫_ℝ ∧ ⟪p,v⟫_ℝ < b at hp
  rw [frequency,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp.1]
  exact hp.2.le

lemma zero_of_ae_false (hf : ∀ᵐ _ ∂(d.J.diagonal u), False) : u = 0 := by
  have he : d.J.diagonal u univ = 0 := by simpa [ae_iff] using! hf
  have hn := d.total_weight u
  rw [he,ENNReal.toReal_zero] at hn
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn.symm)

theorem band_of_lower (he : d.LowerBound v b) : d.J.projection (band v b) = 0 := by
  apply ContinuousLinearMap.ext
  intro w
  let u := d.J.projection (band v b) w
  have ha : ∀ᵐ p ∂(d.J.diagonal u), p ∈ band v b :=
    d.ae_projection (band_open v b).measurableSet w
  have hu : ⟪d.o.Ω,u⟫_ℂ = 0 := by
    apply (d.ae_excited _).mp
    filter_upwards [ha] with p hp
    rintro rfl
    have ht := hp.1
    simp [frequency] at ht
  obtain ⟨y,hy⟩ := LinearPMap.mem_domain_iff.mp (d.band_domain v b w)
  have hl := he u y hy hu
  rw [d.form_integral hy,← d.integral_scalar] at hl
  have hn : 0 ≤ᵐ[d.J.diagonal u] (fun p => b - (frequency v p).re) :=
    ha.mono fun _ hp => sub_nonneg.mpr hp.2.le
  have hi := (integrable_const b).sub (d.form_finite hy)
  have hz : (∫ p, b - (frequency v p).re ∂(d.J.diagonal u)) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hn)
    rw [integral_sub (integrable_const b) (d.form_finite hy)]
    exact sub_nonpos.mpr hl
  have hh := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz
  apply d.zero_of_ae_false (u := u)
  filter_upwards [ha,hh] with p hp hp'
  exact (sub_pos.mpr hp.2).ne' hp'

theorem band_iff (hv : ‖spatial v‖ < v 3) (b : ℝ) :
    d.J.projection (band v b) = 0 ↔ d.LowerBound v b :=
  ⟨d.lower_of_band hv,d.band_of_lower⟩

theorem energy_gap_iff (b : ℝ) :
    d.J.projection {p | p 3 ∈ Ioo 0 b} = 0 ↔
    ∀ u y, (u,y) ∈ d.hamiltonian.graph → ⟪d.o.Ω,u⟫_ℂ = 0 →
      b * ‖u‖^2 ≤ (⟪u,y⟫_ℂ).re := by
  have he : band timeAxis b = {p | p 3 ∈ Ioo 0 b} := by
    ext p
    simp only [band,mem_ofPred_eq,frequency_time,Complex.ofReal_re]
  rw [← he]
  exact d.band_iff time_timelike b

end Data
end TensorWightman.QFT.Last
