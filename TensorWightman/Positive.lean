module

public import TensorWightman.Translation

@[expose] public section

open scoped ContDiff

/-! Positive distributions and their scalar measures. -/
section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}

def wave (x p : H4) : ℂ := Complex.exp ((⟪p,x⟫_ℝ : ℂ) * Complex.I)

lemma wave_continuous : Continuous (fun z : H4 × H4 => wave z.1 z.2) :=
  Continuous.cexp ((Complex.continuous_ofReal.comp (continuous_snd.inner continuous_fst)).mul continuous_const)

lemma wave_fixed (x : H4) : Continuous (wave x) :=
  by
  unfold wave
  exact Continuous.cexp ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul continuous_const)

@[simp] lemma wave_zero (p : H4) : wave 0 p = 1 := by simp [wave]

@[simp] lemma wave_norm (x p : H4) : ‖wave x p‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma wave_add (x y p : H4) : wave (x+y) p = wave x p * wave y p := by
  simp only [wave,inner_add_right,Complex.ofReal_add,add_mul,Complex.exp_add]

@[simp] lemma wave_star (x p : H4) : conj (wave x p) = wave (-x) p := by
  simp [wave,← Complex.exp_conj]

lemma wave_mode (x p : H4) : wave ((2 * Real.pi) • x) p = mode x p := by
  simp only [wave,mode,real_inner_smul_right,real_inner_comm p x]

lemma wave_unique [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ x, charFun μ x = charFun ν x) : μ = ν := by
  apply measure_ext_fourier
  intro x
  simp_rw [← wave_mode]
  exact h _

variable (M) in
def Motion.shift (x : H4) := M.onStates (M.pureTranslation x)

lemma Motion.shift_zero (M : Motion E) (u : E) : M.shift 0 u = u := by
  have h := M.action.at_zero u
  change M.shift (pos 0) u = u at h
  simpa using! h

lemma Motion.shift_add (M : Motion E) (x y : H4) (u : E) :
    M.shift (x+y) u = M.shift x (M.shift y u) := by
  have h : M.pureTranslation (x+y) = M.pureTranslation x * M.pureTranslation y := by
    apply M.coordinates.injective
    apply Prod.ext
    · apply Subtype.ext
      rw [(M.productCoordinates _ _).1,(M.translationCoordinates _).1,
        (M.translationCoordinates _).1,(M.translationCoordinates _).1,mul_one]
    · rw [(M.productCoordinates _ _).2,(M.translationCoordinates _).2,
        (M.translationCoordinates _).1,(M.translationCoordinates _).2,
        (M.translationCoordinates _).2,add_comm]
      rfl
  rw [shift,h,M.composition]
  rfl

lemma Motion.move_shift (M : Motion E) (x : H4) (u v : E) :
    ⟪M.shift x u,v⟫_ℂ = ⟪u,M.shift (-x) v⟫_ℂ := by
  have h : ⟪M.shift x u,M.shift x (M.shift (-x) v)⟫_ℂ = ⟪u,M.shift (-x) v⟫_ℂ :=
    M.action.inner _ _ _
  rwa [← M.shift_add,add_neg_cancel,M.shift_zero] at h

/-- No joint resolution or covariance of a spectral measure is assumed. -/
def Law (M : Motion E) (u : E) (μ : Measure H4) : Prop :=
  ∀ x, charFun μ x = ⟪u,M.shift x u⟫_ℂ

lemma Law.unique [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : Law M u μ) (g : Law M u ν) : μ = ν :=
  wave_unique fun x => (h x).trans (g x).symm

lemma Law.gram (h : Law M u μ) (x y : H4) :
    ⟪M.shift x u,M.shift y u⟫_ℂ = charFun μ (-x+y) := by
  rw [M.move_shift,← M.shift_add,h]

end TensorWightman.QFT.Last
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}
namespace Bochner
open scoped FourierTransform

abbrev Test := SchwartzMap H4 ℂ
abbrev transform : Test ≃L[ℂ] Test := FourierTransform.fourierCLE ℂ (SchwartzMap _ ℂ)
def scale (x : H4) := (2 * Real.pi) • x
lemma scale_continuous : Continuous scale := by unfold scale; fun_prop

lemma scale_add (x y : H4) : scale (x+y) = scale x + scale y := smul_add _ x y
lemma scale_neg (x : H4) : scale (-x) = -scale x := smul_neg _ x

lemma mode_neg (x p : H4) : mode (-x) p = conj (mode x p) := by
  simp only [← wave_mode,wave_star,smul_neg]

lemma mode_add (x y p : H4) : mode (x+y) p = mode x p * mode y p := by
  simp only [← wave_mode,smul_add,wave_add]

lemma mode_norm (x p : H4) : ‖mode x p‖ = 1 := by
  rw [← wave_mode,wave_norm]

lemma forward (f : Test) (x : H4) :
    transform f x = ∫ p, mode (-x) p * f p := by
  rw [transform,FourierTransform.fourierCLE_apply,SchwartzMap.fourier_coe,Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with p
  simp only [mode,inner_neg_left,real_inner_comm x p,neg_mul,mul_neg,smul_eq_mul]

lemma inverse (f : Test) (p : H4) : f p = ∫ x, mode x p * transform f x := by
  have he := congrArg (fun F : Test => F p) (transform.symm_apply_apply f)
  change (FourierTransform.fourierCLE ℂ (SchwartzMap _ ℂ)).symm (transform f) p = f p at he
  rw [FourierTransform.fourierCLE_symm_apply,SchwartzMap.fourierInv_coe,Real.fourierInv_eq'] at he
  exact he.symm

theorem correlation (f g : Test) (h : ∀ p, g p = conj (f p) * f p) (z : H4) :
    transform g z = ∫ x, conj (transform f x) * transform f (x+z) := by
  let a (p x : H4) := mode (-z) p * (conj (mode x p * transform f x) * f p)
  have hi : Integrable (uncurry a) (volume.prod volume) := by
    apply (f.integrable.norm.mul_prod (transform f).integrable.norm).mono'
    · have hm : Continuous (fun p : H4 => mode (-z) p) := by
        unfold mode
        exact Continuous.cexp (Continuous.mul
          (Complex.continuous_ofReal.comp (continuous_const.mul
            (continuous_const.inner continuous_id))) continuous_const)
      have h' : Continuous (fun y : H4 × H4 => mode y.2 y.1) := by
        unfold mode
        exact Continuous.cexp (Continuous.mul
          (Complex.continuous_ofReal.comp (continuous_const.mul
            (continuous_snd.inner continuous_fst))) continuous_const)
      exact ((hm.comp continuous_fst).mul ((Complex.continuous_conj.comp
        (h'.mul ((transform f).continuous.comp continuous_snd))).mul
        (f.continuous.comp continuous_fst))).aestronglyMeasurable
    · filter_upwards with y
      change ‖a y.1 y.2‖ ≤ ‖f y.1‖ * ‖transform f y.2‖
      simp only [a,norm_mul,RCLike.norm_conj,mode_norm,one_mul,mul_comm,le_refl]
  calc
    _ = ∫ p, ∫ x, a p x := by
      rw [forward]
      apply integral_congr_ae
      filter_upwards with p
      rw [h]
      simp only [a,integral_const_mul,integral_mul_const,integral_conj,← inverse]
    _ = ∫ x, ∫ p, a p x := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [forward f (x+z),← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with p
      simp only [a,map_mul,neg_add,mode_add,mode_neg]
      ring

end Bochner
end TensorWightman.QFT.Last
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}
namespace Bochner
open scoped FourierTransform

def realTests : Submodule ℝ (H4 → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f}
  zero_mem' := ⟨contDiff_const,by simp [HasCompactSupport,tsupport]⟩
  add_mem' := fun h k => ⟨h.1.add k.1,h.2.add k.2⟩
  smul_mem' := by
    intro c f h
    exact ⟨contDiff_const.smul h.1,h.2.comp_left (smul_zero c)⟩

abbrev D := ↥realTests

namespace D

instance : CoeFun D (fun _ => H4 → ℝ) := ⟨Subtype.val⟩

lemma smooth (a : D) : ContDiff ℝ ∞ (a : H4 → ℝ) := a.2.1
lemma compact (a : D) : HasCompactSupport (a : H4 → ℝ) := a.2.2
lemma cont (a : D) : Continuous (a : H4 → ℝ) := (smooth a).continuous

@[simp] lemma add_at (a b : D) (p : H4) : (a+b) p = a p + b p := rfl
@[simp] lemma sub_at (a b : D) (p : H4) : (a-b) p = a p - b p := rfl
@[simp] lemma scale_at (c : ℝ) (a : D) (p : H4) : (c • a) p = c * a p := rfl
@[simp] lemma zero_at (p : H4) : (0:D) p = 0 := rfl

def complex (a : D) : Test :=
  testOfCompact (Complex.ofReal ∘ a) (Complex.ofRealCLM.contDiff.comp (smooth a))
    ((compact a).comp_left Complex.ofReal_zero)

@[simp] lemma complex_at (a : D) (p : H4) : complex a p = ↑(a p) := rfl

lemma complex_add (a b : D) : complex (a+b) = complex a + complex b := by
  ext p
  simp

lemma complex_scale (c : ℝ) (a : D) : complex (c • a) = (c : ℂ) • complex a := by
  ext p
  simp

def mul (a : D) {g : H4 → ℝ} (hg : ContDiff ℝ ∞ g) : D :=
  ⟨fun p => a p * g p,(smooth a).mul hg,(compact a).mul_right⟩

def square (a : D) := mul a (smooth a)
@[simp] lemma square_at (a : D) (p : H4) : square a p = a p * a p := rfl

lemma plateau {K : Set H4} (hK : IsCompact K) :
    ∃ a : D, (∀ p, 0 ≤ a p ∧ a p ≤ 1) ∧ ∀ p ∈ K, a p = 1 := by
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0:H4)
  let b : ContDiffBump (0:H4) :=
    ⟨max 1 R,max 1 R+1,lt_of_lt_of_le zero_lt_one (le_max_left _ _),lt_add_one _⟩
  exact ⟨⟨b,b.contDiff,b.hasCompactSupport⟩,fun _ => ⟨b.nonneg,b.le_one⟩,
    fun p hp => b.one_of_mem_closedBall (Metric.closedBall_subset_closedBall
      (le_max_right (1:ℝ) R) (hR hp))⟩

lemma separate {K T : Set H4} (hK : IsClosed K) (hT : IsClosed T) (hd : Disjoint K T) :
    ∃ f : H4 → ℝ, ContDiff ℝ ∞ f ∧ (∀ p, 0 ≤ f p ∧ f p ≤ 1) ∧
      (∀ p ∈ K, f p = 1) ∧ (∀ p ∈ T, f p = 0) := by
  obtain ⟨g,hg,hgc,hgb⟩ := hT.isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  obtain ⟨f,hf,hfc,hfb⟩ := hK.isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  have hf₀ (p) : f p = 0 ↔ p ∈ K := by
    have hh := Set.ext_iff.mp hf p
    simpa [mem_support] using! not_congr hh
  have hg₀ (p) : g p = 0 ↔ p ∈ T := by
    have hh := Set.ext_iff.mp hg p
    simpa [mem_support] using! not_congr hh
  have hn (p) := (hgb (mem_range_self p)).1
  have hm (p) := (hfb (mem_range_self p)).1
  have pos (p) : 0 < g p + f p := by
    by_contra! hc
    exact Set.disjoint_left.mp hd ((hf₀ p).mp (by linarith [hn p,hm p]))
      ((hg₀ p).mp (by linarith [hn p,hm p]))
  refine ⟨fun p => g p / (g p + f p),hgc.div (hgc.add hfc) (fun p => (pos p).ne'),?_,?_,?_⟩
  · exact fun p => ⟨div_nonneg (hn p) (pos p).le,
      (div_le_one (pos p)).mpr (le_add_of_nonneg_right (hm p))⟩
  · intro p hp
    exact (div_eq_one_iff_eq (pos p).ne').mpr (by rw [(hf₀ p).mpr hp,add_zero])
  · intro p hp
    simp only [(hg₀ p).mpr hp,zero_div]

end D

end Bochner
end TensorWightman.QFT.Last
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}
namespace Bochner
open scoped FourierTransform

def Regular (M : Motion E) (u : E) : Prop := Continuous (fun x => M.shift x u)

def orbit (M : Motion E) (u : E) (x : H4) := M.shift (scale x) u
def coefficient (M : Motion E) (u : E) (x : H4) := ⟪u,orbit M u x⟫_ℂ
def read (M : Motion E) (u : E) (a : Test) : ℂ :=
  ∫ x, transform a x * coefficient M u x

def vector (M : Motion E) (u : E) (a : Test) : E :=
  ∫ x, transform a x • orbit M u x

omit [CompleteSpace E] in
lemma orbit_norm (M : Motion E) (u : E) (x : H4) : ‖orbit M u x‖ = ‖u‖ :=
  M.unitary _ _

omit [CompleteSpace E] in
lemma coefficient_bound (M : Motion E) (u : E) (x : H4) :
    ‖coefficient M u x‖ ≤ ‖u‖ * ‖u‖ :=
  (norm_inner_le_norm _ _).trans_eq (by rw [orbit_norm])

omit [CompleteSpace E] in
lemma orbit_shift (M : Motion E) (u : E) (x z : H4) :
    ⟪orbit M u x,orbit M u (x+z)⟫_ℂ = coefficient M u z := by
  rw [orbit,orbit,scale_add,M.move_shift,← M.shift_add,neg_add_cancel_left]
  rfl

omit [CompleteSpace E] in
lemma coefficient_hermitian (M : Motion E) (u : E) (x : H4) :
    coefficient M u (-x) = conj (coefficient M u x) := by
  rw [coefficient,coefficient,inner_conj_symm,orbit,orbit,M.move_shift,scale_neg]

namespace Regular
variable (h : Regular M u)
include h

omit [CompleteSpace E] in
lemma orbit_cont : Continuous (orbit M u) := h.comp scale_continuous

omit [CompleteSpace E] in
lemma coefficient_cont : Continuous (coefficient M u) :=
  continuous_const.inner h.orbit_cont

omit [CompleteSpace E] in
lemma integrable (f : Test) :
    Integrable (fun x => transform f x * coefficient M u x) :=
  ((transform f).integrable.norm.mul_const (‖u‖ * ‖u‖)).mono'
    ((transform f).continuous.mul h.coefficient_cont).aestronglyMeasurable
    (ae_of_all _ fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (coefficient_bound M u x) (norm_nonneg _))

omit [CompleteSpace E] in
lemma vector_int (f : Test) :
    Integrable (fun x => transform f x • orbit M u x) :=
  ((transform f).integrable.norm.mul_const ‖u‖).mono'
    ((transform f).continuous.smul h.orbit_cont).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [norm_smul,orbit_norm])

omit [CompleteSpace E] in
lemma add (a b : Test) : read M u (a+b) = read M u a + read M u b := by
  rw [read,read,read,← integral_add (h.integrable a) (h.integrable b)]
  simp only [map_add,add_apply,add_mul]

end Regular

omit [CompleteSpace E] in
lemma read_smul (M : Motion E) (u : E) (c : ℂ) (a : Test) :
    read M u (c • a) = c * read M u a := by
  simp only [read,_root_.map_smul,smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]

omit [CompleteSpace E] in
lemma read_conj (M : Motion E) (u : E) {a b : Test} (h : ∀ p, b p = conj (a p)) :
    read M u b = conj (read M u a) := by
  rw [read,read,← integral_conj,← integral_neg_eq_self (fun x => transform b x * coefficient M u x)]
  apply integral_congr_ae
  filter_upwards with x
  rw [coefficient_hermitian,map_mul,forward,forward,← integral_conj]
  simp only [h,map_mul,mode_neg,starRingEnd_self_apply,neg_neg]

end Bochner
end TensorWightman.QFT.Last
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}
namespace Bochner
open scoped FourierTransform

namespace Regular
variable (h : Regular M u) (a : Test)
include h

omit [CompleteSpace E] in
lemma double_integrable :
    Integrable (uncurry fun x z : H4 =>
      conj (transform a x) * transform a (x+z) * coefficient M u z) (volume.prod volume) := by
  have hp := measurePreserving_prod_add (volume : Measure H4) volume
  have hg := (transform a).integrable (μ := volume)
  have hi := hg.norm.mul_prod hg.norm
  have hj := (hp.integrable_comp hi.1).mpr hi
  apply (hj.mul_const (‖u‖ * ‖u‖)).mono'
  · have ht := (transform a).continuous
    exact (((Complex.continuous_conj.comp (ht.comp continuous_fst)).mul
      (ht.comp (continuous_fst.add continuous_snd))).mul
      (h.coefficient_cont.comp continuous_snd)).aestronglyMeasurable
  · filter_upwards with p
    change ‖conj (transform a p.1) * transform a (p.1+p.2) * coefficient M u p.2‖ ≤
      (‖transform a p.1‖ * ‖transform a (p.1+p.2)‖) * (‖u‖ * ‖u‖)
    rw [norm_mul,norm_mul,RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_left (coefficient_bound M u p.2) (by positivity)

lemma vector_inner (v : E) :
    ⟪vector M u a,v⟫_ℂ = ∫ x, ⟪transform a x • orbit M u x,v⟫_ℂ := by
  rw [vector,← inner_conj_symm,← integral_inner (h.vector_int a),← integral_conj]
  simp only [inner_conj_symm]

theorem square (b : Test) (hb : ∀ p, b p = conj (a p) * a p) :
    read M u b = ⟪vector M u a,vector M u a⟫_ℂ := by
  calc
    _ = ∫ z, ∫ x, conj (transform a x) * transform a (x+z) * coefficient M u z := by
      simp only [read,integral_mul_const,correlation a b hb]
    _ = ∫ x, ∫ z, conj (transform a x) * transform a (x+z) * coefficient M u z :=
      (integral_integral_swap (h.double_integrable a)).symm
    _ = _ := by
      rw [h.vector_inner]
      apply integral_congr_ae
      filter_upwards with x
      rw [vector,← integral_inner (h.vector_int a),← integral_add_left_eq_self
        (fun y => ⟪transform a x • orbit M u x,transform a y • orbit M u y⟫_ℂ) x]
      apply integral_congr_ae
      filter_upwards with z
      rw [inner_smul_left,inner_smul_right,orbit_shift,mul_assoc]

end Regular

end Bochner
end TensorWightman.QFT.Last
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}
namespace Bochner
open scoped FourierTransform

def Positive (L : D →ₗ[ℝ] ℝ) : Prop := ∀ a : D, (∀ p, 0 ≤ a p) → 0 ≤ L a

lemma Positive.mono {L : D →ₗ[ℝ] ℝ} (h : Positive L) {a b : D}
    (he : ∀ p, a p ≤ b p) : L a ≤ L b := by
  have hv := h (b-a) (fun p => sub_nonneg.mpr (he p))
  rwa [map_sub,sub_nonneg] at hv

lemma D.positive_of_square (L : D →ₗ[ℝ] ℝ) (h : ∀ a, 0 ≤ L (D.square a)) :
    Positive L := by
  intro a ha
  obtain ⟨b,_,hb⟩ := D.plateau (D.compact a)
  have he (ε : ℝ) (hε : 0 < ε) : 0 ≤ L a + ε * L (D.square b) := by
    let r (p : H4) := Real.sqrt (a p + ε)
    have hp (p) := add_pos_of_nonneg_of_pos (ha p) hε
    have hd : ContDiff ℝ ∞ r :=
      ((D.smooth a).add contDiff_const).sqrt (fun p => (hp p).ne')
    have eq : D.square (D.mul b hd) = a + ε • D.square b := by
      apply Subtype.ext
      funext p
      change b p * r p * (b p * r p) = a p + ε * (b p * b p)
      have hs : r p * r p = a p + ε := Real.mul_self_sqrt (hp p).le
      rw [mul_mul_mul_comm,hs]
      by_cases hz : a p = 0
      · rw [hz]
        ring
      · have hk := hb p (subset_closure (show p ∈ support (a : H4 → ℝ) from hz))
        rw [hk]
        ring
    simpa only [eq,map_add,_root_.map_smul,smul_eq_mul] using! h (D.mul b hd)
  have h₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht := (tendsto_const_nhds (x := L a)).add (h₀.mul_const (L (D.square b)))
  rw [zero_mul,add_zero] at ht
  exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun _ hε => he _ hε)

namespace Regular

def L (h : Regular M u) : D →ₗ[ℝ] ℝ where
  toFun a := (read M u (D.complex a)).re
  map_add' := by
    intro a b
    rw [D.complex_add,h.add,Complex.add_re]
  map_smul' := by
    intro c a
    rw [D.complex_scale,read_smul]
    simp [Complex.mul_re]

omit [CompleteSpace E] in
lemma real_value (h : Regular M u) (a : D) :
    read M u (D.complex a) = (h.L a : ℂ) := by
  have ht : read M u (D.complex a) = conj (read M u (D.complex a)) :=
    read_conj M u (by intro p; simp)
  apply Complex.ext
  · rfl
  · have he := congrArg Complex.im ht
    rw [Complex.conj_im] at he
    rw [Complex.ofReal_im]
    linarith

lemma positive (h : Regular M u) : Positive h.L := by
  apply D.positive_of_square
  intro a
  change 0 ≤ (read M u (D.complex (D.square a))).re
  rw [h.square (D.complex a) _ (by intro p; simp)]
  rw [inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow]
  exact sq_nonneg _

end Regular

end Bochner
end TensorWightman.QFT.Last
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}
namespace Bochner
open scoped FourierTransform

open TopologicalSpace

def Covers (a : D) (S : Set H4) := (∀ p, 0 ≤ a p) ∧ ∀ p ∈ S, 1 ≤ a p

def cost (L : D →ₗ[ℝ] ℝ) (K : Compacts H4) :=
  sInf (L '' {a : D | Covers a K})

lemma covers_exist (K : Compacts H4) : ∃ a : D, Covers a K := by
  obtain ⟨a,ha,h⟩ := D.plateau K.isCompact
  exact ⟨a,fun p => (ha p).1,fun p hp => (h p hp).ge⟩

variable {L : D →ₗ[ℝ] ℝ} {K J : Compacts H4}

lemma le_cost {x : ℝ} (h : ∀ a : D, Covers a K → x ≤ L a) : x ≤ cost L K := by
  apply le_csInf
  · obtain ⟨a,ha⟩ := covers_exist K
    exact ⟨L a,a,ha,rfl⟩
  · rintro _ ⟨a,ha,rfl⟩
    exact h a ha

namespace Positive

variable (h : Positive L)
include h

lemma cost_nonneg (K : Compacts H4) : 0 ≤ cost L K := le_cost fun a ha => h a ha.1

lemma cost_le {a : D} (ha : Covers a K) : cost L K ≤ L a := by
  apply csInf_le _ (mem_image_of_mem L ha)
  refine ⟨0,?_⟩
  rintro _ ⟨b,hb,rfl⟩
  exact h _ hb.1

lemma cost_mono (hk : (K : Set H4) ⊆ J) : cost L K ≤ cost L J :=
  le_cost fun _ ha => h.cost_le ⟨ha.1,fun p hp => ha.2 p (hk hp)⟩

lemma subadd (K J : Compacts H4) : cost L (K ⊔ J) ≤ cost L K + cost L J := by
  rw [← sub_le_iff_le_add]
  apply le_cost
  intro a ha
  rw [sub_le_iff_le_add,← sub_le_iff_le_add']
  apply le_cost
  intro b hb
  have hc : Covers (a+b) (K ⊔ J : Compacts H4) := by
    refine ⟨fun p => add_nonneg (ha.1 p) (hb.1 p),?_⟩
    intro p hp
    rcases (show p ∈ (K : Set H4) ∪ J from hp) with hl|hr
    · exact (ha.2 p hl).trans (le_add_of_nonneg_right (hb.1 _))
    · exact (hb.2 p hr).trans (le_add_of_nonneg_left (ha.1 _))
  rw [sub_le_iff_le_add',← map_add]
  exact h.cost_le hc

lemma add_disjoint (hd : Disjoint (K : Set H4) J) :
    cost L (K ⊔ J) = cost L K + cost L J := by
  apply le_antisymm (h.subadd K J)
  apply le_cost
  intro a ha
  obtain ⟨f,hf,hb,hk,hj⟩ := D.separate K.isCompact.isClosed J.isCompact.isClosed hd
  let b := D.mul a hf
  have h₁ : Covers b K := by
    refine ⟨fun p => mul_nonneg (ha.1 _) (hb p).1,?_⟩
    intro p hp
    change 1 ≤ a p * f p
    rw [hk p hp,mul_one]
    exact ha.2 p (Or.inl hp)
  have h₂ : Covers (a-b) J := by
    refine ⟨fun p => sub_nonneg.mpr (mul_le_of_le_one_right (ha.1 p) (hb p).2),?_⟩
    intro p hp
    change 1 ≤ a p - a p * f p
    rw [hj p hp,mul_zero,sub_zero]
    exact ha.2 p (Or.inr hp)
  have he := add_le_add (h.cost_le h₁) (h.cost_le h₂)
  rwa [map_sub,add_sub_cancel] at he

def content (h : Positive L) : Content H4 where
  toFun K := ⟨cost L K,h.cost_nonneg K⟩
  mono' := fun _ _ hs => h.cost_mono hs
  sup_disjoint' := fun _ _ hd _ _ => Subtype.ext (h.add_disjoint hd)
  sup_le' := h.subadd

end Positive

end Bochner
end TensorWightman.QFT.Last
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}
namespace Bochner
open scoped FourierTransform

open TopologicalSpace

lemma D.int (a : D) (μ : Measure H4) [IsFiniteMeasureOnCompacts μ] :
    Integrable (a : H4 → ℝ) μ := (D.cont a).integrable_of_hasCompactSupport (D.compact a)

def evaluation (μ : Measure H4) [IsFiniteMeasureOnCompacts μ] : D →ₗ[ℝ] ℝ where
  toFun a := ∫ p, a p ∂μ
  map_add' a b := integral_add (a.int μ) (b.int μ)
  map_smul' c a := integral_smul c (a : H4 → ℝ)

lemma evaluation_positive (μ : Measure H4) [IsFiniteMeasureOnCompacts μ] :
    Positive (evaluation μ) := fun _ ha => integral_nonneg ha

namespace Positive

variable {L : D →ₗ[ℝ] ℝ} (h : Positive L)

def measure (h : Positive L) := h.content.measure

instance finiteOnCompacts (h : Positive L) : IsFiniteMeasureOnCompacts h.measure := by
  unfold measure
  infer_instance

lemma content_eq (K : Compacts H4) : h.content K = ENNReal.ofReal (cost L K) :=
  ENNReal.coe_nnreal_eq _

lemma on_open (ho : IsOpen S) :
    h.measure S = ⨆ (K : Compacts H4) (_ : (K : Set H4) ⊆ S), ENNReal.ofReal (cost L K) := by
  rw [measure,Content.measure_apply _ ho.measurableSet,Content.outerMeasure_of_isOpen _ _ ho,
    Content.innerContent]
  simp only [h.content_eq]
  rfl

lemma open_bound {a : D} (ho : IsOpen S) (ha : Covers a S) :
    h.measure S ≤ ENNReal.ofReal (L a) := by
  rw [h.on_open ho]
  refine iSup₂_le fun K hk => ENNReal.ofReal_le_ofReal (h.cost_le ?_)
  exact ⟨ha.1,fun p hp => ha.2 p (hk hp)⟩

lemma compact_bound {a : D} (hb : ∀ p, a p ≤ 1) :
    L a ≤ (h.measure (tsupport (a : H4 → ℝ))).toReal := by
  let K : Compacts H4 := ⟨_,(D.compact a).isCompact⟩
  have hl : L a ≤ cost L K := by
    apply le_cost
    intro b he
    apply h.mono
    intro p
    by_cases hp : a p = 0
    · rw [hp]
      exact he.1 p
    · exact (hb p).trans (he.2 p (subset_closure (show p ∈ support (a : H4 → ℝ) from hp)))
  have hh : h.content K ≤ h.measure K := by
    rw [measure,Content.measure_apply _ K.isCompact.measurableSet]
    exact h.content.le_outerMeasure_compacts _
  have hk := ENNReal.toReal_mono K.isCompact.measure_ne_top hh
  rw [h.content_eq,ENNReal.toReal_ofReal (h.cost_nonneg K)] at hk
  exact hl.trans hk

lemma comparison {a b : D} (hb : ∀ p, a p ≤ 1) (hn : ∀ p, 0 ≤ b p)
    (hk : ∀ p ∈ tsupport (a : H4 → ℝ), b p = 1) :
    L a ≤ evaluation h.measure b ∧ evaluation h.measure a ≤ L b := by
  let K := tsupport (a : H4 → ℝ)
  let U := support (a : H4 → ℝ)
  have hK : IsCompact K := (D.compact a).isCompact
  have hU : IsOpen U := isOpen_ne_fun (D.cont a) continuous_const
  have sub : U ⊆ K := subset_closure
  have hi {T : Set H4} (hs : MeasurableSet T) (ht : T ⊆ K) :
      Integrable (T.indicator (1 : H4 → ℝ)) h.measure :=
    (integrable_indicator_iff hs).mpr
      (integrableOn_const ((measure_mono ht).trans_lt hK.measure_lt_top).ne)
  constructor
  · apply (h.compact_bound hb).trans
    rw [← Measure.real,← integral_indicator_one hK.measurableSet]
    apply integral_mono (hi hK.measurableSet Subset.rfl) (b.int _)
    intro p
    by_cases hp : p ∈ K
    · simp only [indicator_of_mem hp,Pi.one_apply,hk p hp,le_refl]
    · rw [indicator_of_notMem hp]
      exact hn p
  · have ht := h.open_bound hU (a := b) ⟨hn,fun p hp => (hk p (sub hp)).ge⟩
    have hu := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
    rw [ENNReal.toReal_ofReal (h b hn),← Measure.real,← integral_indicator_one hU.measurableSet] at hu
    apply le_trans _ hu
    apply integral_mono (a.int _) (hi hU.measurableSet sub)
    intro p
    by_cases hp : p ∈ U
    · rw [indicator_of_mem hp]
      exact hb p
    · rw [indicator_of_notMem hp]
      exact (not_ne_iff.mp (show ¬ a p ≠ 0 from hp)).le

end Positive

end Bochner
end TensorWightman.QFT.Last
end
end
