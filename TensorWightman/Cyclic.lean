module

public import TensorWightman.Fourier
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

@[expose] public section

/-! Cyclic representations of spectral measures and Schwartz multipliers. -/
section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
noncomputable section
namespace TensorWightman.QFT
open Profile

lemma constant_iff_atom (μ : Measure Four) [IsFiniteMeasure μ] :
    (∀ q, coeff μ q = coeff μ 0) ↔ μ ({0} : Set Four)ᶜ = 0 := by
  have z (p : Four) : character 0 p = 1 := by simp [character,mink,Pairing.dot]
  have z' (q : Four) : character q 0 = 1 := by simp [character,mink,Pairing.dot]
  constructor
  · intro h
    let ν := μ univ • Measure.dirac (0:Four)
    have : IsFiniteMeasure ν := by
      constructor
      simp only [ν,Measure.smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem (mem_univ _),mul_one]
      exact measure_lt_top _ _
    have he : μ = ν := by
      apply coeff_ext
      intro q
      rw [h]
      simp only [ν,coeff,z,integral_const,integral_smul_measure,integral_dirac,z',Measure.real]
    rw [he]
    simp [ν,Measure.smul_apply]
  · intro h q
    apply integral_congr_ae
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with p hp
    have he : p = 0 := by simpa using! hp
    rw [he,z,z']

end TensorWightman.QFT
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped InnerProductSpace ENNReal
noncomputable section
namespace TensorWightman.QFT.PVM
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : PVM E)

/-- Orthogonality after all spectral restrictions. -/
def Apart (u v : E) : Prop := ∀ S : Set Four, MeasurableSet S → ⟪P.P S u,v⟫_ℂ = 0
def Independent (s : Set E) : Prop := s.Pairwise (fun u v => P.Apart u v)

lemma move {S : Set Four} (h : MeasurableSet S) (u v : E) :
    ⟪P.P S u,v⟫_ℂ = ⟪u,P.P S v⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, P.adjoint S h]

lemma restrict_pair {S T : Set Four} (hs : MeasurableSet S) (ht : MeasurableSet T)
    (u v : E) : ⟪P.P S u,P.P T v⟫_ℂ = ⟪P.P (S ∩ T) u,v⟫_ℂ := by
  rw [P.move hs,← ContinuousLinearMap.comp_apply,P.inter S T hs ht,P.move (hs.inter ht)]

lemma self {S : Set Four} (hs : MeasurableSet S) (u : E) :
    ⟪P.P S u,P.P S u⟫_ℂ = ((P.μ u S).toReal : ℂ) := by
  rw [P.restrict_pair hs hs,inter_self,P.move hs,← P.diag S hs]

lemma orth {u v : E} (huv : P.Apart u v) : P.Apart v u := by
  intro S hS
  rw [P.move hS,inner_eq_zero_symm]
  exact huv S hS

structure Family where
  base : Set E
  orth : P.Independent base
  total : ∀ u, (∀ i : base, P.Apart i.val u) → u = 0

theorem cyclic : Nonempty (Family P) := by
  let M := {s : Set E | P.Independent s}
  have hf (c : Set (Set E)) (hc : c ⊆ M) (hr : IsChain (· ⊆ ·) c) :
      ∃ s ∈ M, ∀ u ∈ c, u ⊆ s := by
    refine ⟨⋃₀ c,?_,fun _ h => subset_sUnion_of_mem h⟩
    intro u hu v hv ne
    obtain ⟨s,hs,hus⟩ := mem_sUnion.mp hu
    obtain ⟨t,ht,hvt⟩ := mem_sUnion.mp hv
    rcases hr.total hs ht with h|h
    · exact hc ht (h hus) hvt ne
    · exact hc hs hus (h hvt) ne
  obtain ⟨s,hs,hmax⟩ := zorn_subset M hf
  refine ⟨⟨s,hs,?_⟩⟩
  intro u hu
  let : Std.Symm P.Apart := ⟨fun _ _ h => P.orth h⟩
  have ht : insert u s ∈ M :=
    Set.Pairwise.insert_of_symm hs
      (fun v hv _ => P.orth (hu ⟨v,hv⟩))
  have hv : u ∈ s := hmax ht (subset_insert _ _) (mem_insert _ _)
  have he := hu ⟨u,hv⟩ Set.univ MeasurableSet.univ
  rwa [P.univ,ContinuousLinearMap.id_apply,inner_self_eq_zero] at he

namespace Family
variable {P} (F : Family P)
abbrev X := Σ _ : F.base, Four
def includeAt (i : F.base) (p : Four) : F.X := ⟨i,p⟩
def measure : Measure F.X := Measure.sum (fun i : F.base =>
  (P.μ i.val).map (F.includeAt i))
abbrev L := Lp ℂ 2 F.measure

def momentum (x : F.X) : Four := x.snd

lemma measurable_iff (s : Set F.X) :
    MeasurableSet s ↔ ∀ i : F.base, MeasurableSet (F.includeAt i ⁻¹' s) :=
  MeasurableSpace.measurableSet_iInf

lemma measurable_include (i : F.base) : Measurable (F.includeAt i) :=
  fun s hs => (F.measurable_iff s).mp hs i

lemma measurable : Measurable F.momentum :=
  fun _ h => (F.measurable_iff _).mpr fun _ => h

def rect (i : F.base) (S : Set Four) := {x : F.X | x.fst = i ∧ x.snd ∈ S}

variable {F} {i j : F.base} {S T : Set Four}

lemma include_rect (F : Family P) (i : F.base) (S : Set Four) :
    F.includeAt i ⁻¹' F.rect i S = S := by
  ext p
  simp [rect,includeAt]
lemma include_disjoint (h : j ≠ i) (S : Set Four) :
    F.includeAt j ⁻¹' F.rect i S = ∅ := by
  ext p
  simp [rect,includeAt,h]
lemma rect_meas (i : F.base) (hS : MeasurableSet S) : MeasurableSet (F.rect i S) := by
  apply (F.measurable_iff _).mpr
  intro j
  by_cases h : j = i
  · rwa [h,include_rect]
  · rw [include_disjoint h]
    exact MeasurableSet.empty

lemma rect_measure (i : F.base) (hS : MeasurableSet S) :
    F.measure (F.rect i S) = P.μ i.val S := by
  rw [measure,Measure.sum_apply _ (rect_meas i hS),tsum_eq_single i]
  · rw [Measure.map_apply (F.measurable_include i) (rect_meas i hS),include_rect]
  · intro j hj
    rw [Measure.map_apply (F.measurable_include j) (rect_meas i hS),
      include_disjoint hj,measure_empty]

lemma rect_lt (i : F.base) (hS : MeasurableSet S) : F.measure (F.rect i S) ≠ ⊤ := by
  rw [rect_measure i hS]
  exact measure_ne_top _ _

def test (i : F.base) (hS : MeasurableSet S) : F.L :=
  indicatorConstLp 2 (rect_meas i hS) (rect_lt i hS) 1

lemma test_ae (i : F.base) (hS : MeasurableSet S) :
    ⇑(test i hS) =ᵐ[F.measure] (F.rect i S).indicator (fun _ => (1:ℂ)) :=
  indicatorConstLp_coeFn

theorem gram (i j : F.base) (hS : MeasurableSet S) (hT : MeasurableSet T) :
    ⟪test i hS,test j hT⟫_ℂ = ⟪P.P S i.val,P.P T j.val⟫_ℂ := by
  rw [test,L2.inner_indicatorConstLp_one,
    integral_congr_ae (ae_restrict_of_ae (test_ae j hT)),
    integral_indicator (rect_meas j hT),setIntegral_const,Measure.real,Measure.restrict_apply (rect_meas j hT),
    Complex.real_smul,mul_one]
  by_cases hij : i = j
  · subst j
    have he : F.rect i T ∩ F.rect i S = F.rect i (S ∩ T) := by
      ext p
      simp [rect]
      tauto
    rw [he,rect_measure i (hS.inter hT),P.restrict_pair hS hT,
      P.move (hS.inter hT),← P.diag _ (hS.inter hT)]
  · have he : F.rect j T ∩ F.rect i S = ∅ := by
      ext p
      exact iff_of_false (fun h => hij (h.2.1.symm.trans h.1.1)) (by simp)
    rw [he,measure_empty,
      P.restrict_pair hS hT,F.orth i.property j.property
        (fun e => hij (Subtype.ext e)) _ (hS.inter hT)]
    simp

lemma rect_inter (i : F.base) (s : Set F.X) :
    s ∩ F.rect i Set.univ = F.rect i (F.includeAt i ⁻¹' s) := by
  ext ⟨j,p⟩
  by_cases h : j = i
  · subst j
    simp [rect,includeAt]
  · simp [rect,h]

lemma fibre (i : F.base) :
    (P.μ i.val).map (F.includeAt i) = F.measure.restrict (F.rect i Set.univ) := by
  ext s hs
  rw [Measure.map_apply (F.measurable_include i) hs,
    Measure.restrict_apply hs,rect_inter,rect_measure _ (F.measurable_include i hs)]

lemma test_total (g : F.L)
    (h : ∀ i : F.base, ∀ S : Set Four, ∀ hS : MeasurableSet S, ⟪test i hS,g⟫_ℂ = 0) :
    g = 0 := by
  apply Lp.ext
  apply Filter.EventuallyEq.trans _ (Lp.coeFn_zero _ _ _).symm
  have hm : MeasurableSet {x | g x = (0 : F.X → ℂ) x} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable g).measurable measurable_const
  apply (Measure.ae_sum_iff' hm).mpr
  intro i
  rw [fibre]
  have : IsFiniteMeasure (F.measure.restrict (F.rect i Set.univ)) := by
    rw [← fibre]
    infer_instance
  have hg : Integrable g (F.measure.restrict (F.rect i Set.univ)) :=
    ((Lp.memLp g).restrict _).integrable (by norm_num)
  apply hg.ae_eq_zero_of_forall_setIntegral_eq_zero
  intro s hs _
  rw [Measure.restrict_restrict hs,rect_inter,
    ← L2.inner_indicatorConstLp_one (rect_meas i (F.measurable_include i hs))
      (rect_lt i (F.measurable_include i hs)) g]
  exact h i _ (F.measurable_include i hs)

end Family
end TensorWightman.QFT.PVM
end
end

section
open Set Filter Topology
open scoped InnerProductSpace
noncomputable section
namespace TensorWightman.QFT.Gram
variable {E F I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (a : I → E) (b : I → F)

def generate : Submodule ℂ (E × F) :=
  Submodule.span ℂ (range (fun i => (a i,b i)))

def graph : Submodule ℂ (E × F) := (generate a b).topologicalClosure

def agrees (u v : E × F) := ⟪u.1,v.1⟫_ℂ = ⟪u.2,v.2⟫_ℂ

lemma extend_right {v : E × F} (h : ∀ i, agrees (a i,b i) v)
    {w : E × F} (hw : w ∈ graph a b) : agrees w v := by
  have hc : IsClosed {u : E × F | agrees u v} :=
    isClosed_eq (continuous_fst.inner continuous_const) (continuous_snd.inner continuous_const)
  apply (closure_minimal _ hc) (show w ∈ closure (generate a b : Set (E × F)) from hw)
  intro x hx
  change agrees x v
  refine Submodule.span_induction (p := fun x _ => agrees x v) ?_ ?_ ?_ ?_ hx
  · intro x hx
    obtain ⟨i,rfl⟩ := hx
    exact h i
  · simp [agrees]
  · intro x y _ _ h₁ h₂
    simp only [agrees,Prod.fst_add,Prod.snd_add,inner_add_left] at *
    rw [h₁,h₂]
  · intro c x _ h₁
    simp only [agrees,Prod.smul_fst,Prod.smul_snd,inner_smul_left] at *
    rw [h₁]

lemma agrees.swap {u v : E × F} (h : agrees u v) : agrees v u := by
  simpa only [agrees,inner_conj_symm] using! congrArg (starRingEnd ℂ) h

variable {a b} (h : ∀ i j, ⟪a i,a j⟫_ℂ = ⟪b i,b j⟫_ℂ)

include h in
lemma norm_eq (x : graph a b) : ‖x.val.1‖ = ‖x.val.2‖ := by
  have hx : agrees x.val x.val := by
    apply extend_right a b _ x.property
    intro i
    exact (extend_right a b (v := (a i,b i)) (fun j => h j i) x.property).swap
  rw [agrees,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,
    ← RCLike.ofReal_pow,← RCLike.ofReal_pow,RCLike.ofReal_inj] at hx
  nlinarith [norm_nonneg x.val.1,norm_nonneg x.val.2]

def left (h : ∀ i j, ⟪a i,a j⟫_ℂ = ⟪b i,b j⟫_ℂ) : graph a b →ₗᵢ[ℂ] E where
  toLinearMap := (LinearMap.fst ℂ E F).comp (graph a b).subtype
  norm_map' := by
    intro x
    change ‖x.val.1‖ = ‖(x.val : E × F)‖
    rw [Prod.norm_def,norm_eq h,max_self]

def right (h : ∀ i j, ⟪a i,a j⟫_ℂ = ⟪b i,b j⟫_ℂ) : graph a b →ₗᵢ[ℂ] F where
  toLinearMap := (LinearMap.snd ℂ E F).comp (graph a b).subtype
  norm_map' := by
    intro x
    change ‖x.val.2‖ = ‖(x.val : E × F)‖
    rw [Prod.norm_def,norm_eq h,max_self]

def gen (a : I → E) (b : I → F) (i : I) : graph a b :=
  ⟨(a i,b i),(generate a b).le_topologicalClosure (Submodule.subset_span ⟨i,rfl⟩)⟩

def Total (a : I → E) := ∀ x, (∀ i, ⟪a i,x⟫_ℂ = 0) → x = 0

theorem onto {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [CompleteSpace G] [CompleteSpace E] (U : G →ₗᵢ[ℂ] E) (ha : Total a)
    (hi : ∀ i, ∃ x, U x = a i) : Function.Surjective U := by
  have hc : IsClosed (LinearMap.range U.toLinearMap : Set E) := U.isometry.isClosedEmbedding.isClosed_range
  change Function.Surjective U.toLinearMap
  rw [← LinearMap.range_eq_top,← hc.submodule_topologicalClosure_eq,
    Submodule.topologicalClosure_eq_top_iff,Submodule.eq_bot_iff]
  intro v hv
  apply ha v
  intro i
  exact (Submodule.mem_orthogonal _ _).mp hv (a i) (hi i)

include h in
theorem unitary [CompleteSpace E] [CompleteSpace F] (ha : Total a) (hb : Total b) :
    ∃ U : E ≃ₗᵢ[ℂ] F, ∀ i, U (a i) = b i := by
  have : CompleteSpace (graph a b) := (generate a b).isClosed_topologicalClosure.completeSpace_coe
  let u := LinearIsometryEquiv.ofSurjective (left h)
    (onto (left h) ha (fun i => ⟨gen a b i,rfl⟩))
  let v := LinearIsometryEquiv.ofSurjective (right h)
    (onto (right h) hb (fun i => ⟨gen a b i,rfl⟩))
  refine ⟨u.symm.trans v,fun i => ?_⟩
  change v (u.symm (u (gen a b i))) = _
  rw [u.symm_apply_apply]
  rfl

end TensorWightman.QFT.Gram

namespace TensorWightman.QFT.PVM.Family
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {P : PVM E} (F : Family P)

abbrev Generator := F.base × {S : Set Four // MeasurableSet S}

def ket (x : F.Generator) := P.P x.2.val x.1.val
def coord (x : F.Generator) : F.L := test x.1 x.2.property

theorem ket_total : Gram.Total F.ket :=
  fun u hu => F.total u fun i s hs => hu (i,⟨s,hs⟩)

theorem coord_total : Gram.Total F.coord :=
  fun u hu => test_total u fun i s hs => hu (i,⟨s,hs⟩)

theorem equivalent : ∃ U : E ≃ₗᵢ[ℂ] F.L, ∀ (i : F.base) (S : Set Four)
    (hS : MeasurableSet S), U (P.P S i.val) = test i hS := by
  have h : ∀ i j, ⟪F.ket i,F.ket j⟫_ℂ = ⟪F.coord i,F.coord j⟫_ℂ :=
    fun i j => (gram i.1 j.1 i.2.property j.2.property).symm
  obtain ⟨U,hU⟩ := Gram.unitary h F.ket_total F.coord_total
  exact ⟨U,fun i S hS => hU (i,⟨S,hS⟩)⟩

def U := F.equivalent.choose
lemma U_apply (i : F.base) {S : Set Four} (hS : MeasurableSet S) :
    F.U (P.P S i.val) = test i hS := F.equivalent.choose_spec i S hS

end TensorWightman.QFT.PVM.Family
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped InnerProductSpace ENNReal
noncomputable section
namespace TensorWightman.QFT.PVM.Family
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {P : PVM E} (F : Family P)

def ψ (v : E) (x : F.X) := F.U v x

lemma measurable_ψ (v : E) : Measurable (F.ψ v) :=
  (Lp.stronglyMeasurable (F.U v)).measurable

lemma eval_test (i : F.base) {T : Set Four} (hT : MeasurableSet T) (v : E) :
    ⟪P.P T i.val,v⟫_ℂ = ∫ x in F.rect i T, F.ψ v x ∂F.measure := by
  rw [← F.U.inner_map_map (P.P T i.val) v,F.U_apply i hT,test,L2.inner_indicatorConstLp_one]
  rfl

theorem projection {S : Set Four} (hS : MeasurableSet S) (v : E) :
    F.ψ (P.P S v) =ᵐ[F.measure] (F.momentum ⁻¹' S).indicator (F.ψ v) := by
  have hm := F.measurable hS
  have hh : MemLp ((F.momentum ⁻¹' S).indicator (F.ψ v)) 2 F.measure :=
    (Lp.memLp (F.U v)).indicator hm.nullMeasurableSet
  let g : F.L := hh.toLp _
  have hg : ⇑g =ᵐ[F.measure] (F.momentum ⁻¹' S).indicator (F.ψ v) := hh.coeFn_toLp
  have he : F.U (P.P S v) = g := by
    apply sub_eq_zero.mp
    apply test_total
    intro i T hT
    rw [inner_sub_right,sub_eq_zero,← F.U_apply i hT,F.U.inner_map_map,F.U_apply i hT,
      P.restrict_pair hT hS,F.eval_test i (hT.inter hS),test,L2.inner_indicatorConstLp_one,
      integral_congr_ae (ae_restrict_of_ae hg),setIntegral_indicator hm]
    have ht : F.rect i (T ∩ S) = F.rect i T ∩ (F.momentum ⁻¹' S) := by
      ext x
      simp [rect,momentum,and_assoc]
    rw [ht]
  change ⇑(F.U (P.P S v)) =ᵐ[F.measure] _
  rw [he]
  exact hg

lemma pair (u v : E) :
    ⟪u,v⟫_ℂ = ∫ x, ⟪F.ψ u x,F.ψ v x⟫_ℂ ∂F.measure := by
  rw [← F.U.inner_map_map u v,L2.inner_def]
  rfl

lemma square (v : E) : Integrable (fun x => ‖F.ψ v x‖ ^ 2) F.measure :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (F.U v))).mp (Lp.memLp (F.U v))

lemma norm (u : E) : (∫ x, ‖F.ψ u x‖^2 ∂F.measure) = ‖u‖^2 := by
  have h := F.pair u u
  simp only [inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow,integral_ofReal,
    RCLike.ofReal_inj] at h
  exact h.symm

lemma scalar_projection (P : PVM E) {S : Set Four} (hS : MeasurableSet S) (v : E) :
    ‖P.P S v‖ ^ 2 = (P.μ v S).toReal := by
  have h := P.self hS v
  rw [inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow] at h
  exact Complex.ofReal_inj.mp h

theorem density {S : Set Four} (hS : MeasurableSet S) (v : E) :
    ∫ x in F.momentum ⁻¹' S, ‖F.ψ v x‖ ^ 2 ∂F.measure = (P.μ v S).toReal := by
  rw [← scalar_projection _ hS,← F.norm,← integral_indicator (F.measurable hS)]
  apply integral_congr_ae
  filter_upwards [F.projection hS v] with x hx
  rw [hx]
  by_cases h : x ∈ F.momentum ⁻¹' S <;> simp [h]

def weighted (v : E) := F.measure.withDensity (fun x => ENNReal.ofReal (‖F.ψ v x‖ ^ 2))

theorem law (v : E) : (F.weighted v).map F.momentum = P.μ v := by
  ext S hS
  rw [Measure.map_apply F.measurable hS,weighted,withDensity_apply _ (F.measurable hS),
    ← ofReal_integral_eq_lintegral_ofReal (F.square v).integrableOn
      (ae_of_all _ (fun _ => sq_nonneg _)),
    F.density hS,ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma zero_measure (P : PVM E) {S : Set Four} (hS : MeasurableSet S) (hz : P.P S = 0) (v : E) :
    P.μ v S = 0 := by
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by simp)).mp
  rw [← scalar_projection P hS,hz]
  simp

theorem supported {S : Set Four} (hS : MeasurableSet S) (hz : P.P Sᶜ = 0) :
    ∀ᵐ x ∂F.measure, F.momentum x ∈ S := by
  apply (Measure.ae_sum_iff' (F.measurable hS)).mpr
  intro i
  rw [ae_iff]
  change ((P.μ i.val).map (F.includeAt i)) (F.momentum ⁻¹' Sᶜ) = 0
  rw [Measure.map_apply (F.measurable_include i) (F.measurable hS.compl)]
  exact zero_measure P hS.compl hz i.val

end TensorWightman.QFT.PVM.Family
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped InnerProductSpace ENNReal
noncomputable section
namespace TensorWightman.QFT.PVM.Family
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {P : PVM E} (F : Family P)

lemma mem_mult (g : F.X → ℂ) (hg : Measurable g) {C : ℝ} (hb : ∀ x, ‖g x‖ ≤ C) (v : E) :
    MemLp (fun x => g x * F.ψ v x) 2 F.measure := by
  apply (Lp.memLp (F.U v)).of_le_mul (c := C)
    (hg.mul (F.measurable_ψ v)).aestronglyMeasurable
  exact ae_of_all _ fun x => (norm_mul _ _).le.trans
    (mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _))

theorem exists_mult (g : F.X → ℂ) (hg : Measurable g) {C : ℝ} (hb : ∀ x, ‖g x‖ ≤ C) :
    ∃ M : E →L[ℂ] E, ∀ v, ∀ᵐ x ∂F.measure, F.ψ (M v) x = g x * F.ψ v x := by
  let H (v : E) : F.L := (F.mem_mult g hg hb v).toLp _
  have he (v : E) : ⇑(H v) =ᵐ[F.measure] fun x => g x * F.U v x :=
    (F.mem_mult g hg hb v).coeFn_toLp
  let N : E →ₗ[ℂ] F.L := {
    toFun := H
    map_add' := by
      intro u v
      apply Lp.ext
      filter_upwards [he (u+v),he u,he v,Lp.coeFn_add (H u) (H v),
        Lp.coeFn_add (F.U u) (F.U v)] with x hs hu hv h₁ h₂
      rw [hs,h₁,map_add,h₂,Pi.add_apply,Pi.add_apply,hu,hv,mul_add]
    map_smul' := by
      intro c v
      apply Lp.ext
      filter_upwards [he (c • v),he v,Lp.coeFn_smul c (H v),
        Lp.coeFn_smul c (F.U v)] with x hs hv h₁ h₂
      rw [RingHom.id_apply,hs,h₁,_root_.map_smul,h₂,Pi.smul_apply,Pi.smul_apply,hv,
        smul_eq_mul,smul_eq_mul,mul_left_comm] }
  have hN : ∀ v, ‖N v‖ ≤ C * ‖v‖ := by
    intro v
    rw [← F.U.norm_map v]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [he v] with x hx
    change ‖H v x‖ ≤ _
    rw [hx,norm_mul]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  refine ⟨F.U.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (N.mkContinuous C hN),
    fun v => ?_⟩
  change ⇑(F.U (F.U.symm (H v))) =ᵐ[F.measure] _
  rw [F.U.apply_symm_apply]
  exact he v

lemma char_norm (q p : Four) : ‖character q p‖ = 1 := by
  rw [character,show ‖Complex.exp _‖ = _ from Complex.norm_exp _]
  simp

/-- No assumption that the originally given translations are functions
of P. This follows from their diagonal matrix coefficients. -/
theorem translate {A : Action E} (h : A.Represents P.μ) (q : Four) (v : E) :
    ∀ᵐ x ∂F.measure, F.ψ (A.T q v) x = character q (F.momentum x) * F.ψ v x := by
  obtain ⟨M,hM⟩ := F.exists_mult (fun x => character q (F.momentum x))
    ((continuous_character q).measurable.comp F.measurable)
    (C := 1) (fun x => (char_norm _ _).le)
  have he (u : E) : ⟪u,A.T q u⟫_ℂ = ⟪u,M u⟫_ℂ := by
    rw [← h,coeff,← F.law,integral_map F.measurable.aemeasurable
      (continuous_character q).aestronglyMeasurable,F.pair]
    have hd := integral_withDensity_eq_integral_smul₀ (F.square u).aemeasurable.real_toNNReal
      (fun x => character q (F.momentum x))
    apply hd.trans
    apply integral_congr_ae
    filter_upwards [hM u] with x hx
    rw [hx,← smul_eq_mul,inner_smul_right,inner_self_eq_norm_sq_to_K,
      NNReal.smul_def,Real.coe_toNNReal _ (sq_nonneg _),← Complex.coe_smul,smul_eq_mul]
    change (↑(‖F.ψ u x‖^2) : ℂ) * _ = _ * (↑‖F.ψ u x‖ : ℂ)^2
    rw [Complex.ofReal_pow,mul_comm]
  have hh : (A.T q).toLinearMap = M.toLinearMap := by
    apply (ext_inner_map _ _).mp
    intro u
    simpa only [inner_conj_symm] using! congrArg (starRingEnd ℂ) (he u)
  rw [show A.T q v = M v from LinearMap.congr_fun hh v]
  exact hM v

def energy (x : F.X) := (F.momentum x).1

end TensorWightman.QFT.PVM.Family
end
end

section
open MeasureTheory Set Filter Topology Metric
open scoped Real
noncomputable section
namespace TensorWightman.QFT
open Residual
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
  {C S : Set P} {W : SchwartzMap P ℂ →L[ℂ] ℂ}

lemma germ_eq (h : Carriers.OnCompact C W) (hc : IsClosed C)
    {f g : SchwartzMap P ℂ} (he : ∀ p ∈ C, ⇑f =ᶠ[𝓝 p] ⇑g) : W f = W g := by
  have ht : Reduction.Carried C W := by simpa only [inter_self] using! Carriers.inter h h hc hc
  rw [← sub_eq_zero,← map_sub]
  apply ht
  intro p hp
  filter_upwards [he p hp] with q hq
  exact sub_eq_zero.mpr hq

def pull (T : P ≃L[ℝ] P) (f : SchwartzMap P ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ T f

/-- Different smooth cutoffs on the true support give the same value.
This applies to distributions with normal derivatives on the cone. -/
theorem pulled_packet (h : Carriers.OnCompact C W) (hc : IsClosed C) (hs : C ⊆ S)
    {T : P ≃L[ℝ] P} (ht : MapsTo T C S) {L K : Form P}
    (hl : L ∈ Residual.interior S) (hk : K ∈ Residual.interior S)
    (he : ∀ p, K p = L (T p)) :
    W (packet S K) = W (pull T (packet S L)) := by
  apply germ_eq h hc
  intro p hp
  have hn := (T.continuous.tendsto p).eventually (packet_near hl (ht hp))
  filter_upwards [packet_near hk (hs hp),hn] with q hq hq'
  change packet S K q = packet S L (T q)
  exact hq.trans ((congrArg Complex.exp (he q)).trans hq'.symm)

/-- Local holomorphy on a nonlinear curve of exponents. The estimates
for Schwartz-valued packets are those of the published library. -/
theorem curve_analytic (W : SchwartzMap P ℂ →L[ℂ] ℂ) {L : ℂ → Form P}
    (hl : Continuous L) (hd : ∀ p : P, Differentiable ℂ (fun z : ℂ => L z p))
    {z : ℂ} (hz : L z ∈ Residual.interior S) :
    AnalyticAt ℂ (fun w => W (packet S (L w))) z := by
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hl.continuousAt.preimage_mem_nhds ((interior_open S).mem_nhds hz))
  apply SchwartzIntegral.analytic W (G := fun w => packet S (L w)) _ hr
  · intro p
    have hall : Differentiable ℂ (fun w : ℂ =>
        Residual.cutoff S zero_lt_one p • Complex.exp (L w p)) := by
      simp only [Complex.real_smul]
      exact (differentiable_const _).mul (hd p).cexp
    have he (w : ℂ) (hw : w ∈ closedBall z r) :
        packet S (L w) p = Residual.cutoff S zero_lt_one p • Complex.exp (L w p) :=
      packet_apply (hr' hw) _
    refine ⟨?_,?_⟩
    · exact hall.differentiableOn.congr (fun w hw => he w (ball_subset_closedBall hw))
    · rw [closure_ball z hr.ne']
      exact hall.continuous.continuousOn.congr he
  · intro u hu
    exact ((packet_cont (A := S) (L := L u) (hr' hu)).comp hl.continuousAt).continuousWithinAt

lemma real_accumulation {f g : ℂ → ℂ}
    (hr : ∀ᶠ t : ℝ in 𝓝 0, f t = g t) :
    (0 : ℂ) ∈ closure ({z | f z = g z} \ {0}) := by
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hr
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hr hε)
  have hm : b ∈ ball (0:ℝ) r := by
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos hb]
    exact (lt_min_iff.mp hb').1
  refine ⟨↑b,⟨hr' hm,Complex.ofReal_ne_zero.mpr hb.ne'⟩,?_⟩
  rw [dist_zero_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb]
  exact (lt_min_iff.mp hb').2
/-- Real covariance on ordinary Schwartz tests propagates to any
connected arc of strictly damped exponents. The right-hand side is an
explicit entire matrix coefficient of the finite tensor representation. -/
theorem orbit (h : Carriers.OnCompact C W) (hc : IsClosed C) (hs : C ⊆ S)
    {L : ℂ → Form P} (hl : Continuous L)
    (hd : ∀ p : P, Differentiable ℂ (fun z : ℂ => L z p))
    {T : ℝ → P ≃L[ℝ] P} (ht : ∀ a, MapsTo (T a) C S)
    (he : ∀ (a : ℝ) p, L a p = L 0 (T a p))
    {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hr : ∀ a : ℝ, W (pull (T a) (packet S (L 0))) = g a)
    {U : Set ℂ} (hu : IsPreconnected U) (hz : 0 ∈ U)
    (hi : ∀ z ∈ U, L z ∈ Residual.interior S) {z : ℂ} (hz' : z ∈ U) :
    W (packet S (L z)) = g z := by
  have ha : AnalyticOnNhd ℂ (fun w => W (packet S (L w))) U :=
    fun w hw => curve_analytic W hl hd (hi w hw)
  have hb : AnalyticOnNhd ℂ g U := fun w _ => hg.analyticAt w
  apply ha.eqOn_of_preconnected_of_mem_closure hb hu hz _ hz'
  apply real_accumulation
  have hn : ∀ᶠ a : ℝ in 𝓝 0, L a ∈ Residual.interior S := by
    have ho := (interior_open S).preimage (hl.comp Complex.continuous_ofReal)
    exact ho.mem_nhds (by simpa using! hi 0 hz)
  filter_upwards [hn] with a ha'
  exact (pulled_packet h hc hs (ht a) (hi _ hz) ha' (he a)).trans (hr a)

end TensorWightman.QFT
end
end
