module

public import TensorWightman.Evaluation
public import TensorWightman.Cluster

@[expose] public section

/-! Cluster criteria on sampled words and operator realizations. -/
section
/-! A Fourier average of one scalar correlation measures its atom
at zero without assuming a cluster property. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Cluster
open Profile Last Last.Bochner
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v a b : E}

/-- The test function in position space is the Fourier transform of
a fixed plateau. Its integral equals one. -/
def average (c : H4 → ℂ) (R : ℝ) :=
  ∫ x, transform (D.complex plate) x * c (scale (R • x))

lemma shrink (p : H4) :
    Tendsto (fun R : ℝ => (plate (R • p) : ℂ)) atTop (𝓝 (mark {0} p)) := by
  by_cases hp : p = 0
  · simp [hp,plate_one (p := 0) (by simp),mark]
  have hv := norm_pos_iff.mpr hp
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (2 / ‖p‖)] with R hR
  have h : plate (R • p) = 0 := by
    apply bump.zero_of_le_dist
    rw [dist_zero_right,norm_smul,Real.norm_of_nonneg
      ((show 0 < 2 / ‖p‖ by positivity).le.trans hR)]
    exact (div_le_iff₀ hv).mp hR
  simp [mark,hp,h]

lemma average_limit (h : Regular M u) :
    Tendsto (average (pair M u u)) atTop (𝓝 ⟪h.bochner.cut origin,u⟫_ℂ) := by
  have ht : Tendsto (fun R : ℝ => ∫ p, (plate (R • p) : ℂ) ∂h.lawMeasure)
      atTop (𝓝 (∫ p, mark {0} p ∂h.lawMeasure)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ)) _
      _ (integrable_const _) (ae_of_all _ shrink)
    · exact Eventually.of_forall fun r => (Complex.continuous_ofReal.comp
        (plate.cont.comp (show Continuous (fun p : H4 => r • p) by fun_prop))).aestronglyMeasurable
    · exact Eventually.of_forall fun r => ae_of_all _ fun p => by
        rw [Complex.norm_real,Real.norm_of_nonneg (plate_nonneg _)]
        exact plate_le _
  have he : (∫ p, mark {0} p ∂h.lawMeasure) = ⟪h.bochner.cut origin,u⟫_ℂ := by
    rw [mark,integral_indicator origin,integral_const,Measure.real,Measure.restrict_apply_univ,
      Complex.real_smul,mul_one,← inner_conj_symm,h.bochner.cut_diag]
    simp
  rw [he] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  have hx := read_window M u plate 0 (inv_pos.mpr hR)
  rw [h.compact_eval _ (window_support _ _),window_origin] at hx
  simpa only [D.complex_at,dilate,localAverage,inv_inv,zero_add] using! hx

end TensorWightman.QFT.Cluster
end
end

section
/-! Three scalar characterizations of a simple invariant vacuum.
Both diagonal versions only use compactly smeared words. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Cluster
open Profile Last Last.Bochner
open Reconstruction Wightman
open Corr (SpaceTest)
variable {ι : Type} {l : Filter ι} {z : ι → H4}
variable {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {V : Cyclic W.kernel E}

def Mean (W : Functionals L) :=
  ∀ p : Words L, Compact p → Tendsto (average (W.coefficient p p)) atTop
    (𝓝 (conj (W.W p) * W.W p))

def Sparse (W : Functionals L) :=
  ∀ p : Words L, Compact p → ∃ x : ℕ → H4, Escapes atTop x ∧
    Tendsto (fun n => W.coefficient p p (x n)) atTop (𝓝 (conj (W.W p) * W.W p))

def Factor (W : Functionals L) (l : Filter ι) (z : ι → H4) :=
  ∀ p q : Words L, Tendsto (fun i => W.coefficient p q (z i)) l
    (𝓝 (conj (W.W p) * W.W q))

def SomeSequence (W : Functionals L) := ∃ x : ℕ → H4, Factor W atTop x

namespace WordSystem
variable (s : WordSystem M V)
include s

theorem mean_iff : Simple M V ↔ Mean W := by
  rw [s.diagonal_iff]
  refine forall_congr' fun p => forall_congr' fun _ => ?_
  have he := average_limit (s.regular (V.ket p))
  rw [s.coefficient,← s.applied] at he
  exact ⟨fun hx => hx ▸ he,tendsto_nhds_unique he⟩

theorem sparse_iff : Simple M V ↔ Sparse W := by
  rw [s.diagonal_iff]
  refine forall_congr' fun p => forall_congr' fun _ => ?_
  have hl (x : ℕ → H4) (hx : Escapes atTop x) :
      Tendsto (fun i => W.coefficient p p (x i)) atTop
        (𝓝 ⟪s.P (V.ket p),V.ket p⟫_ℂ) := by
    rw [← s.coefficient]
    exact s.limit hx _ _
  constructor
  · intro he
    exact ⟨ray,ray_escapes,he ▸ hl _ ray_escapes⟩
  · rintro ⟨x,hx,ht⟩
    exact tendsto_nhds_unique (hl _ hx) ht

theorem all_sequences [l.IsCountablyGenerated] (hs : Simple M V) (hz : Escapes l z) :
    Factor W l z := by
  intro p q
  have ht := s.factorization hs hz (V.ket p) (V.ket q)
  have hf (a : Words L) : ⟪V.vacuum.Ω,V.ket a⟫_ℂ = W.W a := V.gram [] a
  rw [← inner_conj_symm _ V.vacuum.Ω,hf,hf] at ht
  rw [← s.coefficient]
  exact ht

theorem some_iff : Simple M V ↔ SomeSequence W := by
  refine ⟨fun h => ⟨ray,s.all_sequences h ray_escapes⟩,?_⟩
  rintro ⟨x,hx⟩
  have hp : Clusters M V.vacuum V.ket := by
    refine ⟨x,fun p q => ?_⟩
    have ht := hx p q
    have hf (a : Words L) : ⟪V.vacuum.Ω,V.ket a⟫_ℂ = W.W a := V.gram [] a
    rw [← inner_conj_symm _ V.vacuum.Ω,hf,hf]
    rw [← s.coefficient] at ht
    exact ht
  exact hp.unique V.total

theorem equivalent : SomeSequence W ↔ Mean W ∧ Sparse W :=
  s.some_iff.symm.trans (by rw [← s.mean_iff,← s.sparse_iff,and_self])

end WordSystem

end TensorWightman.QFT.Cluster
end
end

section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Cluster
open Profile Last Last.Bochner
open Reconstruction Wightman
open Corr (SpaceTest)
variable {ι : Type} {l : Filter ι} {z : ι → H4}
variable {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {V : Cyclic W.kernel E}
    {R : Labels L} {Tag : Type} {r : Tag → ℕ} {D : ℝ} {G : Set L}

structure Basic (W : Functionals L) (R : Labels L) : Prop where
  covariant : W.Covariant R
  locality : W.Local
  forward : ∀ p, SpectralZero (W.coefficient p p) futureSetᶜ

namespace Basic
variable (h : Basic W R)

theorem system (h : Basic W R) : WordSystem (W.space.vectors.motion h.covariant) W.space.vectors :=
  ⟨W.space.vectors.translate h.covariant,h.locality,h.forward⟩

include h in
theorem mean_iff : Mean W ↔ SomeSequence W :=
  h.system.mean_iff.symm.trans h.system.some_iff

include h in
theorem sparse_iff : Sparse W ↔ SomeSequence W :=
  h.system.sparse_iff.symm.trans h.system.some_iff

theorem equivalent : Conditions W R ↔ Basic W R ∧ (Mean W ∨ Sparse W) := by
  constructor
  · intro s
    let h : Basic W R := ⟨s.covariant,s.locality,s.forward⟩
    exact ⟨h,Or.inl (h.mean_iff.mpr s.cluster)⟩
  · rintro ⟨h,hc⟩
    exact ⟨h.covariant,h.locality,h.forward,hc.elim h.mean_iff.mp h.sparse_iff.mp⟩

lemma conditions (h : Basic W R) (hu : Mean W ∨ Sparse W) : Conditions W R :=
  equivalent.mpr ⟨h,hu⟩

include h in
theorem cluster [l.IsCountablyGenerated] (hu : Mean W ∨ Sparse W) (hz : Escapes l z) :
    Factor W l z :=
  h.system.all_sequences (h.system.some_iff.mpr (h.conditions hu).cluster) hz

open Wightman.FieldsOn

end Basic

end TensorWightman.QFT.Cluster
end
end

section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Cluster
open Profile Last Last.Bochner
open Reconstruction
open Corr (SpaceTest)
open Residual ChargeBoundary

def Determines (X : Set SpaceTest) :=
  ∀ D : SpaceTest →L[ℂ] ℂ, (∀ f ∈ X, D f = 0) → ∀ f, D f = 0

def convolution (f g : SpaceTest) : SpaceTest :=
  Bochner.transform (Modulation.summable (K := waves (.refl ℝ H4))
    (waves_re _) f (Bochner.transform.symm g) volume).test

lemma convolution_apply (D : SpaceTest →L[ℂ] ℂ) (f g : SpaceTest) :
    D (convolution f g) = ∫ x, f x * D (shiftTest x g) := by
  let I := Modulation.summable (K := waves (.refl ℝ H4))
    (waves_re _) f (Bochner.transform.symm g) volume
  change (D.comp Bochner.transform.toContinuousLinearMap) I.test = _
  rw [SchwartzIntegral.interchange]
  apply integral_congr_ae
  filter_upwards with x
  rw [_root_.map_smul,smul_eq_mul]
  rfl

lemma convolution_swap (f g : SpaceTest) : convolution f g = convolution g f := by
  apply SchwartzMap.ext
  intro y
  let δ : SpaceTest →L[ℂ] ℂ := TensorWightman.pointEvaluation y
  change δ (convolution f g) = δ (convolution g f)
  rw [convolution_apply,convolution_apply,← integral_sub_left_eq_self _ volume y]
  apply integral_congr_ae
  filter_upwards with x
  change f (y-x) * shiftTest (y-x) g y = g x * shiftTest x f y
  rw [shift_value,shift_value,sub_sub_cancel,mul_comm]

theorem smooth_limit_test (D : SpaceTest →L[ℂ] ℂ) (f : SpaceTest) :
    Tendsto (fun k => D (convolution (center k) f)) atTop (𝓝 (D f)) := by
  have he : shiftTest 0 f = f := by
    apply SchwartzMap.ext
    intro x
    rw [shift_value,sub_zero]
  have hl := centered_limit (D.continuous.comp (shift_continuous f))
  simp only [comp_apply,he] at hl
  simp only [convolution_apply]
  exact hl

def samples (N : ℕ) : Set SpaceTest :=
  range (fun j : ℕ × ℕ => shiftTest (TopologicalSpace.denseSeq H4 j.1) (center (N+j.2)))

theorem samples_countable (N : ℕ) : (samples N).Countable := countable_range _

theorem samples_determine (N : ℕ) : Determines (samples N) := by
  intro D hD f
  have hh (k : ℕ) (hk : N ≤ k) (x : H4) : D (shiftTest x (center k)) = 0 := by
    refine closure_minimal (s := range (TopologicalSpace.denseSeq H4))
      (t := {x | D (shiftTest x (center k)) = 0}) ?_
      (isClosed_eq (D.continuous.comp (shift_continuous (center k))) continuous_const)
      (TopologicalSpace.denseRange_denseSeq H4 x)
    rintro _ ⟨i,rfl⟩
    apply hD
    exact ⟨(i,k-N),by simp [Nat.add_sub_of_le hk]⟩
  apply tendsto_nhds_unique (smooth_limit_test D f)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop N] with k hk
  simp only [convolution_swap (center k),convolution_apply,hh k hk,mul_zero,integral_zero]

theorem samples_shape {N : ℕ} {f : SpaceTest} (hf : f ∈ samples N) :
    HasCompactSupport ⇑f ∧ (∀ x, (f x).im = 0 ∧ 0 ≤ (f x).re) ∧ (∫ x, f x) = 1 := by
  obtain ⟨⟨i,k⟩,rfl⟩ := hf
  dsimp only
  refine ⟨shift_compact _ (center_compact _),fun x => ?_,?_⟩
  · rw [shift_value]
    exact ⟨center_real _ _,(localBump _).nonneg_normed _⟩
  · simp only [shift_value,sub_eq_add_neg,integral_add_right_eq_self]
    change (∫ x, ((localBump (N+k)).normed volume x : ℂ)) = _
    refine (integral_ofReal (𝕜 := ℂ) (μ := volume) (f := (localBump (N+k)).normed volume)).trans ?_
    rw [ContDiffBump.integral_normed]
    rfl

end TensorWightman.QFT.Cluster
end
end

section
/-! A determining family of tests and spanning field labels suffice,
even when the correlations are only separately continuous. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Cluster
open Profile Last Last.Bochner
open Reconstruction Wightman
open Corr (SpaceTest)
variable {ι : Type} {l : Filter ι} {z : ι → H4}
variable {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {V : Cyclic W.kernel E}
    {R : Labels L} {Tag : Type} {r : Tag → ℕ} {D : ℝ} {G : Set L}

variable {X : Set SpaceTest}

def Sample (G : Set L) (X : Set SpaceTest) (p : Words L) :=
  ∀ a ∈ p, a.1 ∈ G ∧ a.2 ∈ X

omit [AddCommGroup L] [Module ℂ L] in
lemma sample_append {p : Words L} (hp : Sample G X p) {i : L} {f : SpaceTest}
    (hi : i ∈ G) (hf : f ∈ X) : Sample G X (p ++ [(i,f)]) := by
  intro b hb
  rcases List.mem_append.mp hb with h | h
  · exact hp b h
  · rw [List.mem_singleton.mp h]
    exact ⟨hi,hf⟩

def Slots (c : Words L → ℂ) := ∀ l r : Words L,
  ∃ F : L →ₗ[ℂ] SpaceTest →L[ℂ] ℂ, ∀ i f, c (l ++ (i,f)::r) = F i f

lemma Determines.insert (hx : Determines X) (hg : Submodule.span ℂ G = ⊤)
    (F : L →ₗ[ℂ] SpaceTest →L[ℂ] ℂ) (h : ∀ i ∈ G, ∀ f ∈ X, F i f = 0)
    (i : L) (f : SpaceTest) : F i f = 0 := by
  have he : Submodule.span ℂ G ≤ LinearMap.ker F := by
    apply Submodule.span_le.mpr
    intro j hj
    exact ContinuousLinearMap.ext (hx (F j) (h j hj))
  rw [hg] at he
  have hj : F i = 0 := he Submodule.mem_top
  rw [hj]
  rfl

theorem Determines.words (hx : Determines X) (hg : Submodule.span ℂ G = ⊤)
    {c : Words L → ℂ} (hc : Slots c) (h : ∀ p, Sample G X p → c p = 0)
    (r : Words L) : c r = 0 := by
  suffices ∀ p, Sample G X p → c (p ++ r) = 0 from this [] (by simp [Sample])
  induction r with
  | nil => simpa using! h
  | cons a r ih =>
    intro p hp
    obtain ⟨F,hF⟩ := hc p r
    rw [hF]
    refine hx.insert hg F ?_ _ _
    intro j hj g hq
    rw [← hF]
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using!
      ih _ (sample_append hp hj hq)

variable (V)

omit [CompleteSpace E] in
def vectorSlot (l r : Words L) : L →ₗ[ℂ] SpaceTest →L[ℂ] E where
  toFun i := ⟨vary V l r i,vary_continuous V l r i⟩
  map_add' i j := by
    apply ContinuousLinearMap.ext
    intro f
    change V.ket (l ++ (i+j,f)::r) = V.ket (l ++ (i,f)::r) + V.ket (l ++ (j,f)::r)
    apply V.test
    intro a
    simp only [inner_add_right,V.gram,Functionals.kernel,← List.append_assoc,
      W.at_slot,map_add,add_apply]
  map_smul' c i := by
    apply ContinuousLinearMap.ext
    intro f
    change V.ket (l ++ (c • i,f)::r) = c • V.ket (l ++ (i,f)::r)
    apply V.test
    intro a
    simp only [inner_smul_right,V.gram,Functionals.kernel,← List.append_assoc,
      W.at_slot,_root_.map_smul,smul_apply,smul_eq_mul]

omit [CompleteSpace E] in
lemma vector_slots (A : E →L[ℂ] ℂ) : Slots (fun p => A (V.ket p)) := by
  intro l r
  refine ⟨{ toFun := fun i => A.comp (vectorSlot V l r i)
            map_add' := ?_
            map_smul' := ?_ },fun _ _ => rfl⟩
  · intro i j
    ext f
    simp
  · intro c i
    ext f
    simp

omit [CompleteSpace E] in
theorem Determines.annihilates (hx : Determines X) (hg : Submodule.span ℂ G = ⊤)
    (P : E →L[ℂ] E) (h : ∀ p, Sample G X p → P (V.ket p) = 0) : P = 0 := by
  apply V.total.annihilates
  intro r
  apply V.total.test
  intro q
  refine hx.words hg (vector_slots V ((innerSL ℂ (V.ket q)).comp P)) ?_ r
  intro p hp
  simp [h p hp]

end TensorWightman.QFT.Cluster
end
end

section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Cluster
open Profile Last Last.Bochner
open Reconstruction Wightman
open Corr (SpaceTest)
variable {ι : Type} {l : Filter ι} {z : ι → H4}
variable {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {V : Cyclic W.kernel E}
    {R : Labels L} {Tag : Type} {r : Tag → ℕ} {D : ℝ} {G : Set L}

variable {X : Set SpaceTest}

lemma absent {S : Set H4} (hs : IsOpen S) (h : ∀ u, Regular M u) (u : E) :
    SpectralZero (fun x => ⟪u,M.shift x u⟫_ℂ) S ↔ (laws h).P S u = 0 := by
  have he := (laws h).mass hs.measurableSet u
  rw [(h u).spectral_zero_iff hs]
  change (laws h).μ u S = 0 ↔ _
  constructor
  · intro hz
    rw [hz,ENNReal.toReal_zero] at he
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp he)
  · intro hz
    rw [hz,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at he
    exact (ENNReal.toReal_eq_zero_iff _).mp he.symm |>.resolve_right (measure_ne_top _ _)

theorem Determines.diagonal (hx : Determines X) (hg : Submodule.span ℂ G = ⊤)
    (h : W.Covariant R) {S : Set H4} (hs : IsOpen S) :
    (∀ p, Sample G X p → SpectralZero (W.coefficient p p) S) ↔
    (∀ p, SpectralZero (W.coefficient p p) S) := by
  refine ⟨fun hc p => ?_,fun ha p _ => ha p⟩
  let U := W.space.vectors
  have hr : ∀ u, Regular (U.motion h) u := by
    refine U.total.regular ?_
    intro q
    rw [U.coefficient]
    exact (W.continuous_coefficient _ _).continuousAt
  have he (q : Words L) :
      SpectralZero (W.coefficient q q) S ↔ (laws hr).P S (U.ket q) = 0 := by
    rw [← U.coefficient h,absent hs hr]
  have hp := hx.annihilates U hg ((laws hr).P S) (fun q hq => (he q).mp (hc q hq))
  rw [he,hp]
  rfl

namespace WordSystem
variable (s : WordSystem M V)
include s

theorem sampled_iff (hx : Determines X) (hg : Submodule.span ℂ G = ⊤) :
    Simple M V ↔ ∀ p, Sample G X p →
      ⟪s.P (V.ket p),V.ket p⟫_ℂ = conj (W.W p) * W.W p := by
  have hV (p : Words L) : ⟪V.vacuum.Ω,V.ket p⟫_ℂ = W.W p := V.gram [] p
  constructor
  · intro h p _
    rw [s.applied,vacuum_cut _ V.vacuum s.fixes h,V.vacuum.project,inner_smul_left,hV]
  · intro hd u hu
    have he : s.P = V.vacuum.P := by
      apply sub_eq_zero.mp
      apply hx.annihilates V hg
      intro p hp
      rw [sub_apply]
      apply sub_eq_zero.mpr
      apply s.only_if
      rw [← inner_conj_symm _ V.vacuum.Ω,hV,hd p hp]
    refine ⟨⟪V.vacuum.Ω,u⟫_ℂ,?_⟩
    rw [← V.vacuum.project,← he,s.projects_fixed u hu]

end WordSystem

end TensorWightman.QFT.Cluster
end
end

section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Cluster
open Profile Last Last.Bochner
open Reconstruction Wightman
open Corr (SpaceTest)
variable {ι : Type} {l : Filter ι} {z : ι → H4}
variable {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {V : Cyclic W.kernel E}
    {R : Labels L} {Tag : Type} {r : Tag → ℕ} {D : ℝ} {G : Set L}

variable {X : Set SpaceTest}

def Test (W : Functionals L) (p : Words L) :=
  Tendsto (average (W.coefficient p p)) atTop (𝓝 (conj (W.W p) * W.W p)) ∨
    ∃ z : ℕ → H4, Escapes atTop z ∧
      Tendsto (fun n => W.coefficient p p (z n)) atTop (𝓝 (conj (W.W p) * W.W p))

def Checks (W : Functionals L) (G : Set L) (X : Set SpaceTest) :=
  ∀ p, Sample G X p → SpectralZero (W.coefficient p p) futureSetᶜ ∧ Test W p

theorem WordSystem.test_iff (s : WordSystem M V) (p : Words L) :
    Test W p ↔ ⟪s.P (V.ket p),V.ket p⟫_ℂ = conj (W.W p) * W.W p := by
  have he := average_limit (s.regular (V.ket p))
  rw [s.coefficient,← s.applied] at he
  constructor
  · rintro (h | ⟨x,hx,ht⟩)
    · exact tendsto_nhds_unique he h
    · rw [← s.coefficient] at ht
      exact tendsto_nhds_unique (s.limit hx _ _) ht
  · intro h
    exact Or.inl (h ▸ he)

theorem Determines.checks (hx : Determines X) (hg : Submodule.span ℂ G = ⊤)
    (h : W.Covariant R) (hl : W.Local) : Checks W G X ↔ Conditions W R := by
  constructor
  · intro ha
    have hs := (hx.diagonal hg h future_closed.isOpen_compl).mp (fun p hp => (ha p hp).1)
    let s := (Basic.mk h hl hs).system
    have hu := (s.sampled_iff hx hg).mpr (fun p hp => (s.test_iff p).mp (ha p hp).2)
    exact ⟨h,hl,hs,s.some_iff.mp hu⟩
  · intro hc p hp
    let s := (Basic.mk h hl hc.forward).system
    exact ⟨hc.forward p,(s.test_iff p).mpr
      ((s.sampled_iff hx hg).mp (s.some_iff.mpr hc.cluster) p hp)⟩

theorem sampled_conditions (hg : Submodule.span ℂ G = ⊤) (N : ℕ) :
    Conditions W R ↔ W.Covariant R ∧ W.Local ∧ Checks W G (samples N) :=
  ⟨fun h => ⟨h.covariant,h.locality,
    ((samples_determine N).checks hg h.covariant h.locality).mpr h⟩,
    fun ⟨h,hl,hc⟩ => ((samples_determine N).checks hg h hl).mp hc⟩

open Wightman.FieldsOn

end TensorWightman.QFT.Cluster
end
end

section
/-! In a given Wightman representation the cluster property follows
from the operator hypotheses, prior to any charge or gap argument. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Cluster
open Profile Last Last.Bochner
open Wightman Reconstruction
open Corr (SpaceTest)
variable {L E : Type} [AddCommGroup L] [Module ℂ L]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {d : Last.Data E} {Tag : Type} {r : Tag → ℕ}
    {F : FieldsOn d L} (C : F.Components r)
    {ι : Type} {l : Filter ι} {z : ι → H4}
open Original

theorem original : WordSystem d.M (realization C) where
  translate := translation C
  locality := local_test C
  forward := Original.forward C

lemma original_simple : WordSystem.Simple d.M (realization C) := d.uniqueVacuum

include C in
theorem original_limit [l.IsCountablyGenerated] (hz : Escapes l z) (u v : E) :
    Tendsto (fun i => ⟪u,d.M.shift (z i) v⟫_ℂ) l
      (𝓝 (⟪u,d.o.Ω⟫_ℂ * ⟪d.o.Ω,v⟫_ℂ)) :=
  (original C).factorization (original_simple C) hz u v

include C in
theorem original_words [l.IsCountablyGenerated] (hz : Escapes l z) (p q : Words L) :
    Tendsto (fun i => F.vacuumWord (dagger F.adjointLabel p ++ shiftWord (z i) q))
      l (𝓝 (conj (F.vacuumWord p) * F.vacuumWord q)) :=
  (original C).all_sequences (original_simple C) hz p q

theorem original_mean : Mean (functionals C) :=
  (original C).mean_iff.mp (original_simple C)

theorem original_sequence : SomeSequence (functionals C) :=
  (original C).some_iff.mp (original_simple C)

end TensorWightman.QFT.Cluster
end
end

section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Cluster
open Profile Last Last.Bochner
open Wightman Reconstruction
open Corr (SpaceTest)
variable {L E : Type} [AddCommGroup L] [Module ℂ L]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {d : Last.Data E} {Tag : Type} {r : Tag → ℕ}
    {F : FieldsOn d L} (C : F.Components r)
    {R : Labels L}
open Original

/-- The given label action is the indicated Lorentz representation
in the coordinate chart and commutes with the label involution. -/
structure Compatible (F : FieldsOn d L) (R : Labels L) : Prop where
  labels : ∀ g, F.onLabels g = R.transform (d.M.coordinates g).1
  adjoint : ∀ a i, R.transform a (F.adjointLabel i) = F.adjointLabel (R.transform a i)

namespace Compatible
variable (h : Compatible F R)

def image (d : Last.Data E) (g : d.M.G) := Frame.coordinates.symm (d.M.coordinates g)

variable (F) in
lemma tests (g : d.M.G) (f : SpaceTest) : F.onTests g f = (image d g).onTest f := by
  apply SchwartzMap.ext
  intro x
  rw [F.pullback,Frame.pullback]
  rfl

include h in
lemma covariance (g : d.M.G) (p : Words L) :
    d.M.onStates g (F.polynomial p : E) = (F.polynomial (R.act (image d g) p) : E) := by
  induction p with
  | nil => exact F.fixes g
  | cons a p ih =>
    rcases a with ⟨i,f⟩
    have hv : (⟨d.M.onStates g (F.polynomial p),F.invariant g (F.polynomial p).2⟩ : F.domain) =
        F.polynomial (R.act (image d g) p) := Subtype.ext ih
    rw [polynomial_cons,F.covariance,h.labels,tests,hv,R.act_cons,polynomial_cons]
    rfl

include h in
theorem invariant (a : Frame) (p : Words L) : F.vacuumWord (R.act a p) = F.vacuumWord p := by
  let g := d.M.coordinates.symm (Frame.coordinates a)
  have ha : image d g = a := by simp only [image,g,Equiv.apply_symm_apply,Equiv.symm_apply_apply]
  have hu : ⟪d.M.onStates g d.o.Ω,d.M.onStates g (F.polynomial p : E)⟫_ℂ =
      F.vacuumWord p := d.M.action.inner _ _ _
  rwa [F.fixes,h.covariance,ha] at hu

theorem conditions (h : Compatible F R) : Conditions (functionals C) R where
  covariant := ⟨fun g => h.adjoint g.lin,h.invariant⟩
  locality := local_test C
  forward := Original.forward C
  cluster := original_sequence C

lemma boost_image (d : Last.Data E) (b : Space3) :
    image d (d.M.action.pureBoost b) = Frame.boostAt b := by
  let a := Frame.boostAt b
  let g := d.M.coordinates.symm (Frame.coordinates a)
  have he : image d g = a := by simp only [image,g,Equiv.apply_symm_apply,Equiv.symm_apply_apply]
  suffices d.M.action.pureBoost b = g by rw [this,he]
  apply d.M.action.faithful
  · change _ = (Last.lorentz (image d g).lin).toCLM
    rw [he,d.M.action.linear_boost]
    exact (Frame.linear_boost b).symm
  · change _ = Last.pos.symm (image d g).offset
    rw [he,d.M.action.shift_boost]
    exact (map_zero Last.pos.symm).symm

include h in
lemma boost_labels (b : Space3) :
    R.onLabel (Frame.boostAt b) = F.onLabels (d.M.action.pureBoost b) := by
  rw [← boost_image d]
  erw [h.labels (d.M.action.pureBoost b)]
  rfl

include h in
def components : Reconstruction.Components (functionals C) R r where
  C := C.C
  hermitian := C.hermitian
  boosts a t i := by rw [h.boost_labels]; exact C.real a t i
  span := C.span

end Compatible

end TensorWightman.QFT.Cluster
end
end

section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Cluster
open Profile Last Last.Bochner
open Wightman Reconstruction
open Corr (SpaceTest)
variable {L E : Type} [AddCommGroup L] [Module ℂ L]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {d : Last.Data E} {Tag : Type} {r : Tag → ℕ}
    {F : FieldsOn d L} (C : F.Components r)
    {R : Labels L}
open Original

open Reconstruction.Functionals
namespace Compatible

variable (h : Compatible F R)

def identify : (functionals C).Hilbert ≃ₗᵢ[ℂ] E :=
  (functionals C).space.vectors.identify (realization C)

theorem identify_word (p : Words L) :
    identify C ((functionals C).space.vectors.ket p) = F.polynomial p :=
  (functionals C).space.vectors.identify_word (realization C) p

theorem only_map (A : (functionals C).Hilbert ≃ₗᵢ[ℂ] E)
    (ha : ∀ p, A ((functionals C).space.vectors.ket p) = F.polynomial p) :
    A = identify C :=
  ((functionals C).space.vectors.unitary (realization C)).unique ha (identify_word C)

theorem original_field (i : L) (f : SpaceTest) (u : (functionals C).space.vectors.domain) :
    let V := (functionals C).space.vectors
    V.transport (realization C) (V.field i f u) = F.restrictedAt i f (V.transport (realization C) u) := by
  rw [← fields_agree C]
  exact (functionals C).space.vectors.intertwines_field (realization C) i f u

lemma all_motion (g : d.M.G) (v : E) :
    (realization C).action (h.conditions C).covariant (image d g) v = d.M.onStates g v := by
  let a := (realization C).action (h.conditions C).covariant (image d g)
  refine (realization C).agrees (A := a.toLinearMap) (B := (d.M.onStates g).toLinearMap)
    a.continuous (d.M.onStates g).continuous ?_ v
  intro p
  exact ((realization C).action_apply (h.conditions C).covariant _ p).trans (h.covariance g p).symm

theorem original_group (g : d.M.G) (u : (functionals C).Hilbert) :
    identify C ((physical (h.conditions C)).M.onStates (show (physical (h.conditions C)).M.G
      from image d g) u) = d.M.onStates g (identify C u) :=
  ((functionals C).space.vectors.intertwines_motion (realization C) (h.conditions C)
    (image d g) u).trans (h.all_motion C _ _)

theorem original_projection {S : Set H4} (hs : MeasurableSet S)
    (u : (functionals C).Hilbert) :
    identify C ((physical (h.conditions C)).J.projection S u) =
      d.J.projection S (identify C u) := by
  have he := (functionals C).space.vectors.intertwines_projection
    (realization C) (h.conditions C) hs u
  rw [projections_agree C (h.conditions C) hs] at he
  exact he

theorem original_generator {H : (functionals C).Hilbert →ₗ.[ℂ] (functionals C).Hilbert}
    {K : E →ₗ.[ℂ] E} (hh : Generates (physical (h.conditions C)) H) (hk : Generates d K)
    (u v : (functionals C).Hilbert) :
    (u,v) ∈ H.graph ↔ (identify C u,identify C v) ∈ K.graph :=
  (functionals C).space.vectors.intertwines_generator (realization C) (h.conditions C) hh
    ((generator_agrees C (h.conditions C) K).mpr hk) u v

end Compatible

end TensorWightman.QFT.Cluster
end
end

section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Cluster
open Profile Last Last.Bochner
open Reconstruction Wightman
open Corr (SpaceTest)
variable {ι : Type} {l : Filter ι} {z : ι → H4}
variable {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {V : Cyclic W.kernel E}
    {R : Labels L} {Tag : Type} {r : Tag → ℕ} {D : ℝ} {G : Set L}

open Wightman.FieldsOn
variable {N : ℕ} (hg : Submodule.span ℂ G = ⊤) (h : W.Covariant R)
    (hl : W.Local) (hc : Checks W G (samples N))

include hg h hl hc

theorem sampled_limit [l.IsCountablyGenerated] (hz : Escapes l z) : Factor W l z := by
  have hs := (sampled_conditions hg N).mpr ⟨h,hl,hc⟩
  let s := (Basic.mk h hl hs.forward).system
  exact s.all_sequences (s.some_iff.mpr hs.cluster) hz

end TensorWightman.QFT.Cluster
end
end
