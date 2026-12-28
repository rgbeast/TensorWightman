module

public import TensorWightman.Fourier

@[expose] public section

open scoped ContDiff

/-! Forward tubes, ordered sampling and vector-valued momentum distributions. -/
section
open Set MeasureTheory Filter Topology Metric
open scoped InnerProductSpace
namespace TensorWightman.Insertion
open Profile Intervals Vacuum Carriers
noncomputable section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A smooth real frequency cutoff. The support fits into a bounded
neighborhood of a compact subset of the four-dimensional gap momentum. -/
structure Bump where
  K : Set Four
  compact : IsCompact K
  δ : ℝ
  pos : 0 < δ

namespace Bump
variable (h : Bump) (π : P →L[ℝ] Four)

def val := Residual.cutoff h.K h.pos

lemma support : HasCompactSupport h.val :=
  isCompact_iff_isClosed_bounded.mpr ⟨isClosed_tsupport _,
    h.compact.isBounded.thickening.subset (Residual.cutoff_support h.K h.pos)⟩

lemma one (p : Four) (hp : p ∈ h.K) : h.val p = 1 :=
  Residual.cutoff_one h.pos (mem_thickening_iff.mpr ⟨p,hp,by
    rw [dist_self]; exact div_pos h.pos (by norm_num)⟩)

lemma growth : Function.HasTemperateGrowth (h.val ∘ π) := by
  have hs : ContDiff ℝ ∞ h.val := Residual.cutoff_smooth h.K h.pos
  refine ⟨hs.comp π.contDiff,fun i => ?_⟩
  choose C hC using Residual.cutoff_bounds Four h.pos
  let B := ∑ j ∈ Finset.range (i+1), C j
  refine ⟨0,i.factorial * B * ‖π‖^i,fun x => ?_⟩
  rw [pow_zero,mul_one]
  apply norm_iteratedFDeriv_comp_le hs π.contDiff (mod_cast le_top)
  · intro j hj
    exact (hC j _ _).trans (Finset.single_le_sum (f := C)
      (fun k _ => (norm_nonneg _).trans (hC k h.K 0))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  · intro j hj _
    cases j with
    | zero => omega
    | succ j =>
      rw [← norm_iteratedFDeriv_fderiv,show fderiv ℝ π = fun _ => π from funext fun x => π.fderiv]
      cases j with
      | zero => rw [norm_iteratedFDeriv_zero,pow_one]
      | succ j => rw [iteratedFDeriv_succ_const]; simp

def apply : SchwartzMap P ℂ →L[ℝ] SchwartzMap P ℂ :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).flip (h.growth π)

lemma apply_eq (f : SchwartzMap P ℂ) (p : P) : h.apply π f p = h.val (π p) • f p := rfl

end Bump

/-- A compact test missing the inverse image of B can be reproduced
by one smooth multiplier vanishing identically on B. -/
lemma isolate (π : P →L[ℝ] Four) {B : Set Four} (hB : IsClosed B)
    (f : SchwartzMap P ℂ) (hc : HasCompactSupport ⇑f)
    (hf : ∀ x ∈ π ⁻¹' B, ⇑f =ᶠ[𝓝 x] (fun _ => 0)) :
    ∃ h : Bump, h.apply π f = f ∧ ∀ p ∈ B, h.val p = 0 := by
  let K := π '' tsupport ⇑f
  have hk : IsCompact K := IsCompact.image hc π.continuous
  have hd : K ⊆ Bᶜ := by
    rintro p ⟨x,hx,rfl⟩ h
    exact notMem_tsupport_iff_eventuallyEq.mpr (hf x h) hx
  obtain ⟨δ,hδ,ht⟩ := hk.exists_thickening_subset_open hB.isOpen_compl hd
  let h : Bump := ⟨K,hk,δ,hδ⟩
  refine ⟨h,SchwartzMap.ext fun x => ?_,?_⟩
  · rw [Bump.apply_eq]
    by_cases hx : f x = 0
    · simp [hx]
    rw [h.one _ (mem_image_of_mem _ (subset_tsupport _ hx)),one_smul]
  · intro p hp
    by_contra hn
    obtain ⟨x,hx,hd⟩ := mem_thickening_iff.mp
      (Residual.cutoff_support K hδ (subset_tsupport h.val hn))
    exact ht (mem_thickening_iff.mpr ⟨x,hx,by linarith⟩) hp

lemma extend_zero {D : Set (SchwartzMap P ℂ)} (hd : Dense D) (W : SchwartzMap P ℂ →L[ℂ] ℂ) (π : P →L[ℝ] Four)
    {B : Set Four} (hB : IsClosed B)
    (he : ∀ h : Bump, (∀ p ∈ B, h.val p = 0) → ∀ f ∈ D, W (h.apply π f) = 0) :
    OnCompact (π ⁻¹' B) W := by
  intro f hc hf
  obtain ⟨h,hf,hh⟩ := isolate π hB f hc hf
  rw [← hf]
  have ht : IsClosed {g | W (h.apply π g) = 0} :=
    isClosed_eq (W.continuous.comp (h.apply π).continuous) continuous_const
  exact closure_minimal (fun g hg => he h hh g hg) ht (hd f)

/-- Finite intersection of compact-test carriers. -/
lemma all_inter [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
    {ι : Type} (s : Finset ι) {B : ι → Set P} {W : SchwartzMap P ℂ →L[ℂ] ℂ}
    (hc : ∀ i, IsClosed (B i)) (hw : ∀ i, OnCompact (B i) W) :
    OnCompact {p | ∀ i ∈ s, p ∈ B i} W := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro f _ hf
    have h : f = 0 := SchwartzMap.ext fun p => (hf p (by simp)).eq_of_nhds
    rw [h,map_zero]
  | @insert i s _ ih =>
    rw [show {p | ∀ j ∈ insert i s, p ∈ B j} =
        B i ∩ {p | ∀ j ∈ s, p ∈ B j} by ext p; simp]
    apply compact_inter (hw i) ih (hc _)
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ => hc i

end
end TensorWightman.Insertion
end

section
open Set Filter Topology MeasureTheory Metric
open scoped InnerProductSpace
namespace TensorWightman.Tube
open Profile Residual
noncomputable section

abbrev Points (n : ℕ) := Fin n → Four
abbrev RawTest (n : ℕ) := SchwartzMap (Points n) ℂ
abbrev volumeN (n : ℕ) := haarP (Points n)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {n : ℕ}

/-- Euclidean time variables are successive gaps, including the gap
from the plane to the first field. Spatial variables are differences. -/
def positive (n : ℕ) := {y : Points n | ∀ i, 0 < (y i).1}

lemma positive_open (n : ℕ) : IsOpen (positive n) := by
  rw [positive,ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (continuous_fst.comp (continuous_apply i))

/-- Nonnegative real tests, of integral one, with compact support
strictly inside the time-ordered region. -/
structure Smear (n : ℕ) where
  f : Points n → ℝ
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  inside : tsupport f ⊆ positive n
  nonneg : ∀ y, 0 ≤ f y
  mass : (∫ y, f y ∂volumeN n) = 1

namespace Smear

omit [CompleteSpace E] in
lemma integrable (φ : Smear n) {g : Points n → E} (hg : ContinuousOn g (positive n)) :
    Integrable (fun y => φ.f y • g y) (volumeN n) := by
  have hc : Continuous (fun y => φ.f y • g y) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases h : y ∈ tsupport φ.f
    · exact φ.smooth.continuous.continuousAt.smul
        (hg.continuousAt ((positive_open n).mem_nhds (φ.inside h)))
    apply (continuousAt_const (y := (0:E))).congr
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with z hz
    simp [hz]
  exact hc.integrable_of_hasCompactSupport (φ.compact.smul_right (f' := g))

theorem approximates_family {I : Type} (F : I → Smear n) {g : Points n → E} (hg : ContinuousOn g (positive n))
    {x : Points n} (hx : x ∈ positive n)
    (hf : ∀ U ∈ 𝓝 x, ∃ i, tsupport (F i).f ⊆ U) :
    g x ∈ closure (range (fun i => ∫ y, (F i).f y • g y ∂volumeN n)) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hc := hg.continuousAt ((positive_open n).mem_nhds hx)
  obtain ⟨i,hφ⟩ := hf _ (hc.preimage_mem_nhds (ball_mem_nhds _ (half_pos hε)))
  let φ := F i
  have hi : Integrable φ.f (volumeN n) :=
    φ.smooth.continuous.integrable_of_hasCompactSupport φ.compact
  have hj : Integrable (fun y => φ.f y • g x) (volumeN n) := hi.smul_const _
  refine ⟨_,⟨i,rfl⟩,lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  rw [dist_comm,dist_eq_norm]
  have he : (∫ y, φ.f y • g x ∂volumeN n) = g x := by rw [integral_smul_const,φ.mass,one_smul]
  have he' : (∫ y, φ.f y * (ε/2) ∂volumeN n) = ε/2 := by rw [integral_mul_const,φ.mass,one_mul]
  conv_lhs => arg 1; rhs; rw [← he]
  rw [← integral_sub (φ.integrable hg) hj,← he']
  apply norm_integral_le_of_norm_le (hi.mul_const _)
  filter_upwards with y
  by_cases hy : φ.f y = 0
  · simp [hy]
  have hd : dist (g y) (g x) < ε/2 := hφ (subset_tsupport _ hy)
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (φ.nonneg _),← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left hd.le (φ.nonneg _)

end Smear

end
end TensorWightman.Tube

namespace TensorWightman.Tube
open TopologicalSpace
noncomputable section

/-- Any open patch inside the ordered region, permitted to vary
with the number and components of the external fields. -/
structure Patch (n : ℕ) where
  U : Set (Points n)
  isOpen : IsOpen U
  inside : U ⊆ positive n
  nonempty : U.Nonempty

structure Samples {n : ℕ} (B : Patch n) where
  test : ℕ → Smear n
  inside : ∀ i, tsupport (test i).f ⊆ B.U
  fine : ∀ y ∈ B.U, ∀ V ∈ 𝓝 y, ∃ i, tsupport (test i).f ⊆ V

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

end
end TensorWightman.Tube
end

section
open Set Filter Topology MeasureTheory
namespace TensorWightman.Cone
open Tube Profile
noncomputable section

variable {n : ℕ}

def cone (n : ℕ) := {p : Points n | ∀ i, ‖(p i).2‖ ≤ (p i).1}

lemma cone_closed (n : ℕ) : IsClosed (cone n) := by
  rw [cone,ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le
    (continuous_snd.comp (continuous_apply i)).norm (continuous_fst.comp (continuous_apply i))

def temporal (y : Points n) : Module.Dual ℝ (Points n) where
  toFun p := ∑ i, (y i).1 * (p i).1
  map_add' := by
    intro p q
    simp only [Pi.add_apply,Prod.fst_add,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro r p
    simp only [Pi.smul_apply,Prod.smul_fst,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

def positional (y : Points n) : Module.Dual ℝ (Points n) where
  toFun p := ∑ i, Pairing.dot (y i).2 (p i).2
  map_add' := by
    intro p q
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [Pairing.dot]
    ring
  map_smul' := by
    intro r p
    simp only [smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [Pairing.dot]
    ring

lemma t_add (x y p : Points n) :
    temporal (x+y) p = temporal x p + temporal y p := by
  simp [temporal,add_mul,Finset.sum_add_distrib]

lemma s_add (x y p : Points n) :
    positional (x+y) p = positional x p + positional y p := by
  simp only [positional,LinearMap.coe_mk,AddHom.coe_mk]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [Pairing.dot]
  ring

lemma t_mul (r : ℝ) (x p : Points n) :
    temporal (r • x) p = r * temporal x p := by
  simp [temporal,Finset.mul_sum,mul_assoc]

lemma s_mul (r : ℝ) (x p : Points n) :
    positional (r • x) p = r * positional x p := by
  simp only [positional,LinearMap.coe_mk,AddHom.coe_mk,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [Pairing.dot]
  ring

def pairing (n : ℕ) : Points n →ₗ[ℝ] Module.Dual ℝ (Points n) where
  toFun y := temporal y + positional y
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro p
    simp only [LinearMap.add_apply,t_add,s_add]
    ring
  map_smul' := by
    intro r x
    apply LinearMap.ext
    intro p
    simp [t_mul,s_mul]

lemma pairing_zero (y : Points n) (he : pairing n y = 0) : y = 0 := by
  have hh : temporal y y + positional y y = 0 :=
    congrArg (fun f : Module.Dual ℝ (Points n) => f y) he
  change (∑ i, (y i).1 * (y i).1) + (∑ i, Pairing.dot (y i).2 (y i).2) = 0 at hh
  rw [← Finset.sum_add_distrib] at hh
  have hp (i : Fin n) : 0 ≤ (y i).1 * (y i).1 + Pairing.dot (y i).2 (y i).2 := by
    unfold Pairing.dot
    exact add_nonneg (mul_self_nonneg _) (add_nonneg (add_nonneg
      (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _))
  funext i
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hp i)).mp hh i (Finset.mem_univ _)
  unfold Pairing.dot at h
  change y i = (0 : Four)
  ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;> nlinarith

lemma pairing_surjective (n : ℕ) : Function.Surjective (pairing n) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp
  exact (injective_iff_map_eq_zero _).mpr (pairing_zero (n := n))

def exponent (n : ℕ) : Points n →L[ℝ] Residual.Form (Points n) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun y => LinearMap.toContinuousLinearMap {
      toFun := fun p => ⟨-temporal y p,positional y p⟩
      map_add' := by
        intro p q
        apply Complex.ext <;> simp [add_comm]
      map_smul' := by
        intro r p
        apply Complex.ext <;> simp [Complex.real_smul] }
    map_add' := by
      intro x y
      ext1 p
      change (⟨-temporal (x+y) p,positional (x+y) p⟩ : ℂ) =
        ⟨-temporal x p,positional x p⟩ + ⟨-temporal y p,positional y p⟩
      apply Complex.ext <;> simp [t_add,s_add,add_comm]
    map_smul' := by
      intro r y
      ext1 p
      change (⟨-temporal (r • y) p,positional (r • y) p⟩ : ℂ) =
        r • (⟨-temporal y p,positional y p⟩ : ℂ)
      apply Complex.ext <;> simp [t_mul,s_mul,Complex.real_smul] }

lemma exponent_re (y p : Points n) : (exponent n y p).re = -temporal y p := rfl
lemma exponent_im (y p : Points n) : (exponent n y p).im = positional y p := rfl

theorem damping {y : Points n} (hy : y ∈ positive n) :
    exponent n y ∈ Residual.interior (cone n) := by
  have hall : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ i, c < (y i).1 :=
    eventually_all.mpr fun i => eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (hy i))
  have hpos : ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c := self_mem_nhdsWithin
  obtain ⟨c,hc,h⟩ := (hpos.and hall).exists
  change 0 < c at hc
  refine ⟨c,hc,fun p hp => ?_⟩
  rw [exponent_re,neg_le_neg_iff]
  have he (i : Fin n) : 0 ≤ (p i).1 := (norm_nonneg _).trans (hp i)
  have hn : ‖p‖ ≤ ∑ i, (p i).1 := by
    apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun i _ => he i))).mpr
    intro i
    rw [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg (he i),max_eq_left (hp i)]
    exact Finset.single_le_sum (f := fun j => (p j).1) (fun j _ => he j) (Finset.mem_univ i)
  apply (mul_le_mul_of_nonneg_left hn hc.le).trans
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i).le (he i)

variable {W : RawTest n →L[ℂ] ℂ} {B : Patch n}

lemma affine (y d : Points n) (t : ℝ) :
    exponent n (y + t • d) = Residual.line (exponent n y) (exponent n d) t := by
  rw [Residual.line,map_add,_root_.map_smul]
  ext1 p
  simp only [add_apply,smul_apply,
    Complex.real_smul,smul_eq_mul]

theorem section_zero
    (h : ∀ x ∈ B.U, W (Residual.packet (cone n) (exponent n x)) = 0)
    {y : Points n} (hy : y ∈ positive n) :
    W (Residual.packet (cone n) (exponent n y)) = 0 := by
  obtain ⟨x,hx⟩ := B.nonempty
  let d := y - x
  have he : Residual.line (exponent n x) (exponent n d) 1 = exponent n y := by
    simp [Residual.line,d]
  rw [← he]
  apply Residual.line_zero W (damping (B.inside hx)) (he.symm ▸ damping hy)
  have ht : Tendsto (fun t : ℝ => x + t • d) (𝓝 0) (𝓝 x) := by
    simpa using! (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous (fun t : ℝ => x + t • d)).tendsto 0
  filter_upwards [ht (B.isOpen.mem_nhds hx)] with t htx
  rw [← affine]
  exact h _ htx

def shift (x y : Points n) : Points n := fun i => ((x i).1,(y i).2)
def direction (w : Points n) : Points n := fun i => (-(w i).1,0)

lemma represent (x : Points n) (M : Residual.Form (Points n))
    (hM : ∀ p, (M p).re = (exponent n x p).re) :
    ∃ w : Points n, Residual.line (exponent n (shift x w)) (exponent n (direction w))
      Complex.I = M := by
  obtain ⟨w,hw⟩ := pairing_surjective n (Complex.imCLM.comp M).toLinearMap
  refine ⟨w,?_⟩
  ext1 p
  have he : temporal w p + positional w p = (M p).im :=
    congrArg (fun f : Module.Dual ℝ (Points n) => f p) hw
  have h₁ : temporal (direction w) p = -temporal w p := by
    simp [temporal,direction,Finset.sum_neg_distrib]
  have h₂ : positional (direction w) p = 0 := by
    simp [positional,direction,Pairing.dot]
  have h₃ : temporal (shift x w) p = temporal x p := rfl
  have h₄ : positional (shift x w) p = positional w p := rfl
  apply Complex.ext
  · simp [Residual.line,hM p,exponent_re,exponent_im,h₂,h₃]
  · simp [Residual.line,exponent_re,exponent_im,h₁,h₄,← he,add_comm]

/-- The hypotheses involve only the distribution, its support on compact
tests and its Laplace values in a nonempty open Euclidean patch. -/
theorem patch_unique (hs : Carriers.OnCompact (cone n) W)
    (h : ∀ x ∈ B.U, W (Residual.packet (cone n) (exponent n x)) = 0) : W = 0 := by
  obtain ⟨x,hx⟩ := B.nonempty
  have hx' := B.inside hx
  apply Residual.slice_unique hs (damping hx')
  intro M hM
  obtain ⟨w,hw⟩ := represent x M hM
  have hh : M ∈ Residual.interior (cone n) := by
    obtain ⟨c,hc,hd⟩ := damping hx'
    refine ⟨c,hc,fun p hp => ?_⟩
    rw [hM]
    exact hd p hp
  have hy : shift x w ∈ positive n := hx'
  rw [← hw] at hh ⊢
  apply Residual.line_zero W (damping hy) hh
  have ht : Tendsto (fun t : ℝ => shift x w + t • direction w) (𝓝 0) (𝓝 (shift x w)) := by
    simpa using! (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous (fun t : ℝ => shift x w + t • direction w)).tendsto 0
  filter_upwards [ht ((positive_open n).mem_nhds hy)] with t hty
  rw [← affine]
  exact section_zero h hty

end
end TensorWightman.Cone
end

section
open Filter Set Topology MeasureTheory
open scoped InnerProductSpace Classical
namespace TensorWightman.Reflection
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Convergence of the two-copy kernel on pairs of ordered approximants.
No norm convergence of those approximants is included in this condition. -/
def KernelLimit (v : ℕ → E) (z : ℂ) :=
  Tendsto (fun p : ℕ × ℕ => ⟪v p.1,v p.2⟫_ℂ) atTop (𝓝 z)

variable {v : ℕ → E} {z : ℂ}

omit [CompleteSpace E] in
theorem KernelLimit.cauchy (h : KernelLimit v z) : CauchySeq v := by
  have hr : Tendsto (fun p : ℕ × ℕ => (⟪v p.1,v p.2⟫_ℂ).re)
      atTop (𝓝 z.re) := Complex.continuous_re.continuousAt.tendsto.comp h
  have hd : Tendsto (fun n => ‖v n‖^2) atTop (𝓝 z.re) := by
    exact (hr.comp tendsto_atTop_diagonal).congr'
      (Eventually.of_forall fun n => inner_self_eq_norm_sq (𝕜 := ℂ) (v n))
  rw [← prod_atTop_atTop_eq] at hr
  have h1 := hd.comp (tendsto_fst (g := atTop (α := ℕ)))
  have h2 := hd.comp (tendsto_snd (f := atTop (α := ℕ)))
  have hh := ((h1.sub (hr.const_mul 2)).add h2).sqrt
  rw [show z.re - 2 * z.re + z.re = 0 by ring,Real.sqrt_zero] at hh
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  rw [← prod_atTop_atTop_eq]
  apply hh.congr'
  filter_upwards with p
  change Real.sqrt (‖v p.1‖ ^ 2 - 2 * RCLike.re ⟪v p.1,v p.2⟫_ℂ + ‖v p.2‖ ^ 2) =
    dist (v p.1) (v p.2)
  rw [dist_eq_norm,← norm_sub_sq (𝕜 := ℂ),Real.sqrt_sq (norm_nonneg _)]

def limit (v : ℕ → E) : E :=
  if h : CauchySeq v then (cauchySeq_tendsto_of_complete h).choose else 0

theorem KernelLimit.tends (h : KernelLimit v z) : Tendsto v atTop (𝓝 (limit v)) := by
  rw [limit,dite_eq_left h.cauchy]
  exact (cauchySeq_tendsto_of_complete h.cauchy).choose_spec

end
end TensorWightman.Reflection
end

section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace
namespace TensorWightman.Cone
open Tube Profile
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {n : ℕ}

abbrev Distribution (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (n : ℕ) :=
  RawTest n →L[ℂ] E

def scalar (D : Distribution E n) (v : E) := (innerSL ℂ v).comp D

def Spectral (D : Distribution E n) :=
  ∀ v : E, Carriers.OnCompact (cone n) (scalar D v)

def atPoint (D : Distribution E n) (y : Points n) :=
  D (Residual.packet (cone n) (exponent n y))

theorem atPoint_cont (D : Distribution E n) : ContinuousOn (atPoint D) (positive n) := by
  intro y hy
  exact (D.continuous.continuousAt.comp
    ((Residual.packet_cont (damping hy)).comp (exponent n).continuous.continuousAt)).continuousWithinAt

variable [CompleteSpace E]

def smeared (D : Distribution E n) (φ : Smear n) :=
  ∫ y, φ.f y • atPoint D y ∂volumeN n

theorem sample_annihilator {D : Distribution E n} (hs : Spectral D) {B : Patch n}
    (S : Samples B) {v : E} (h : ∀ k, ⟪v,smeared D (S.test k)⟫_ℂ = 0) :
    scalar D v = 0 := by
  have hc : IsClosed {u : E | ⟪v,u⟫_ℂ = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  apply patch_unique (B := B) (hs v)
  intro x hx
  have he := Smear.approximates_family S.test (atPoint_cont D) (B.inside hx) (S.fine x hx)
  exact closure_minimal (show range (fun i => smeared D (S.test i)) ⊆ _ by
    rintro _ ⟨i,rfl⟩; exact h i) hc he

/-- All real-time inputs are specified in the Fourier variables
conjugate to the spacetime gaps. Lists of length zero are allowed. -/
structure Family (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  I : Type
  length : I → ℕ
  fields : ∀ i, Distribution E (length i)
  support : ∀ i, Spectral (fields i)
  cyclic : Dense (Submodule.span ℂ (range
    (fun j : Σ i, RawTest (length i) => fields j.1 j.2)) : Set E)

namespace Family
variable (P : Family E) {U : ∀ i, Patch (P.length i)} (S : ∀ i, Samples (U i))

def sample (j : P.I × ℕ) := smeared (P.fields j.1) ((S j.1).test j.2)

theorem sample_total : Dense (Submodule.span ℂ (range (P.sample S)) : Set E) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff]
  apply le_antisymm _ bot_le
  intro v hv
  have h := (Submodule.mem_orthogonal' _ _).mp hv
  have he : innerSL ℂ v = 0 := by
    apply ContinuousLinearMap.ext_on P.cyclic
    rintro _ ⟨⟨i,φ⟩,rfl⟩
    have hz := sample_annihilator (P.support i) (S i) (v := v)
      (fun k => h _ (Submodule.subset_span (mem_range_self (f := P.sample S) (i,k))))
    exact congrArg (fun W : RawTest (P.length i) →L[ℂ] ℂ => W φ) hz
  change v = 0
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  exact congrArg (fun L : E →L[ℂ] ℂ => L v) he

end Family
end
end TensorWightman.Cone
end
