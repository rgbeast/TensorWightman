module

public import TensorWightman.Uniqueness

@[expose] public section

/-! Weak limits and spacelike clustering. -/
section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Cluster
open Profile Last Last.Bochner
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v a b : E}

lemma inverse_change [IsFiniteMeasure μ] {g : H4 → ℂ} (hg : Integrable g μ)
    (f : Test) {e : H4 → H4} (he : Continuous e) :
    (∫ p, g p * f (e p) ∂μ) =
      ∫ x, (∫ p, g p * mode x (e p) ∂μ) * transform f x := by
  let F := transform f
  have hi : Integrable (uncurry fun p x => g p * mode x (e p) * F x) (μ.prod volume) := by
    apply (hg.norm.mul_prod (F.integrable (μ := volume)).norm).mono'
    · have hc : Continuous (fun z : H4 × H4 => mode z.2 (e z.1)) :=
        by
          unfold mode
          exact Continuous.cexp (Continuous.mul
            (Complex.continuous_ofReal.comp (continuous_const.mul
              (continuous_snd.inner (he.comp continuous_fst)))) continuous_const)
      exact (hg.1.comp_fst.mul hc.aestronglyMeasurable).mul
        (F.continuous.comp continuous_snd).aestronglyMeasurable
    · filter_upwards with z
      change ‖g z.1 * mode z.2 (e z.1) * F z.2‖ ≤ ‖g z.1‖ * ‖F z.2‖
      simp only [norm_mul,mode_norm,mul_one,le_refl]
  calc
    _ = ∫ p, ∫ x, g p * mode x (e p) * F x ∂volume ∂μ := by
      apply integral_congr_ae
      filter_upwards with p
      simp only [F,mul_assoc,integral_const_mul,← Bochner.inverse]
    _ = ∫ x, ∫ p, g p * mode x (e p) * F x ∂μ := integral_integral_swap hi
    _ = _ := by simp only [F,integral_mul_const]

def readAt (c : H4 → ℂ) (f : Test) (z : H4) :=
  ∫ x, c (z + scale x) * transform f x

def pair (M : Motion E) (u v : E) (z : H4) := ⟪u,M.shift z v⟫_ℂ

def filtered [IsFiniteMeasure μ] (h : Law M u μ) (v : E) (f : H4 → ℂ) (z : H4) :=
  ∫ p, h.cross v p * wave z p * f p ∂μ

lemma direct [IsFiniteMeasure μ] (h : Law M u μ) (v : E) (f : Test) (z : H4) :
    readAt (pair M u v) f z = filtered h v f z := by
  rw [filtered,weighted_inversion (times_wave (h.cross_int v) z)]
  simp only [readAt,pair,← wave_mode,mul_assoc,← wave_add,h.cross_wave]
  rfl

lemma reversed [IsFiniteMeasure μ] (h : Law M u μ) (v : E) (f : Test) (z : H4) :
    readAt (fun x => pair M u v (-x)) f z = filtered h v (fun p => f (-p)) (-z) := by
  have hn (x p : H4) : mode x (-p) = wave (-(scale x)) p := by
    rw [← wave_mode]
    simp only [wave,scale,inner_neg_left,inner_neg_right]
  rw [filtered,inverse_change (times_wave (h.cross_int v) (-z)) f continuous_neg]
  simp only [readAt,pair,hn,mul_assoc,← wave_add,h.cross_wave,neg_add]

end TensorWightman.QFT.Cluster
end
end

section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Cluster
open Profile Last Last.Bochner
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v a b : E}

def mark (S : Set H4) := S.indicator (fun _ => (1:ℂ))

lemma norm_mark (S : Set H4) (p : H4) : ‖mark S p‖ ≤ 1 := by
  by_cases h : p ∈ S <;> simp [mark,h]

lemma error_tends {g : ℕ → H4 → ℂ} {S : Set H4} (hs : MeasurableSet S)
    (hc : ∀ n, Continuous (g n)) (hb : ∀ n p, ‖g n p‖ ≤ 1)
    (ht : ∀ᵐ p ∂μ, Tendsto (fun n => g n p) atTop (𝓝 (mark S p)))
    {w : H4 → ℂ} (hw : Integrable w μ) :
    Tendsto (fun n => ∫ p, ‖w p‖ * ‖g n p - mark S p‖ ∂μ) atTop (𝓝 0) := by
  have ha : AEStronglyMeasurable (mark S) μ :=
    aestronglyMeasurable_const.indicator hs
  have hz : (0:ℝ) = ∫ _ : H4, (0:ℝ) ∂μ := by simp
  rw [hz]
  apply tendsto_integral_of_dominated_convergence (fun p => ‖w p‖*2)
    (fun n => hw.1.norm.mul (((hc n).aestronglyMeasurable.sub ha).norm)) (hw.norm.mul_const 2)
  · intro n
    filter_upwards with p
    change ‖‖w p‖ * ‖g n p - mark S p‖‖ ≤ ‖w p‖ * 2
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖w p‖ * ‖g n p - mark S p‖)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (norm_sub_le _ _).trans (by linarith [hb n p,norm_mark S p])
  · filter_upwards [ht] with p hp
    simpa using! (tendsto_const_nhds (x := ‖w p‖)).mul
      (hp.sub (tendsto_const_nhds (x := mark S p))).norm

lemma filter_error [IsFiniteMeasure μ] (h : Law M u μ) (v : E)
    {g : H4 → ℂ} (hc : Continuous g) (hb : ∀ p, ‖g p‖ ≤ 1)
    {S : Set H4} (hs : MeasurableSet S) (z : H4) :
    dist (filtered h v g z) (pair M (h.cut hs) v z) ≤
      ∫ p, ‖h.cross v p‖ * ‖g p - mark S p‖ ∂μ := by
  let w := fun p => h.cross v p * wave z p
  have hi : Integrable w μ := times_wave (h.cross_int v) z
  have hg : Integrable (fun p => w p * g p) μ := by
    apply hi.norm.mono' (hi.1.mul hc.aestronglyMeasurable)
    filter_upwards with p
    exact (norm_mul _ _).trans_le (mul_le_of_le_one_right (norm_nonneg _) (hb p))
  rw [dist_eq_norm,pair,h.cross_translate,← integral_indicator hs]
  change ‖(∫ p, w p * g p ∂μ) - ∫ p, S.indicator w p ∂μ‖ ≤ _
  rw [← integral_sub hg (hi.indicator hs)]
  apply (norm_integral_le_integral_norm _).trans_eq
  apply integral_congr_ae
  filter_upwards with p
  have he : S.indicator w p = w p * mark S p := by
    by_cases hp : p ∈ S <;> simp [mark,hp]
  simp only [he,← mul_sub,norm_mul,w,wave_norm,mul_one]

lemma uniform [IsFiniteMeasure μ] (h : Law M u μ) (v : E)
    {g : ℕ → H4 → ℂ} {S : Set H4} (hs : MeasurableSet S)
    (hc : ∀ n, Continuous (g n)) (hb : ∀ n p, ‖g n p‖ ≤ 1)
    (ht : ∀ᵐ p ∂μ, Tendsto (fun n => g n p) atTop (𝓝 (mark S p))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z, dist (filtered h v (g n) z) (pair M (h.cut hs) v z) < ε := by
  filter_upwards [(error_tends hs hc hb ht (h.cross_int v)).eventually (gt_mem_nhds hε)]
    with n hn z
  exact (filter_error h v (hc n) (hb n) hs z).trans_lt hn

end TensorWightman.QFT.Cluster
end
end

section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Cluster
open Profile Last Last.Bochner
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v a b : E}
variable {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {z : ι → H4}

def Exchange (M : Motion E) (u v a b : E) (l : Filter ι) (z : ι → H4) :=
  ∀ x, ∀ᶠ i in l, pair M u v (z i + x) = pair M a b (-(z i + x))

omit [CompleteSpace E] in
lemma pair_cont (u : E) (h : Regular M v) : Continuous (pair M u v) :=
  continuous_const.inner h

omit [CompleteSpace E] in
lemma pair_le (M : Motion E) (u v : E) (x : H4) : ‖pair M u v x‖ ≤ ‖u‖ * ‖v‖ :=
  (norm_inner_le_norm _ _).trans_eq (by rw [M.shift_norm])

omit [CompleteSpace E] in
lemma read_difference (f : Test) {p q : H4 → ℂ} {B C : ℝ}
    (h₁ : Continuous p) (h₂ : Continuous q)
    (hp : ∀ x, ‖p x‖ ≤ B) (hq : ∀ x, ‖q x‖ ≤ C)
    (he : ∀ x, ∀ᶠ i in l, p (z i+x) = q (z i+x)) :
    Tendsto (fun i => readAt p f (z i) - readAt q f (z i)) l (𝓝 0) := by
  let P (w : H4 → ℂ) (i : ι) (x : H4) := w (z i + scale x) * transform f x
  have hi (w : H4 → ℂ) (hw : Continuous w) (D : ℝ) (hd : ∀ x, ‖w x‖ ≤ D) (i : ι) :
      Integrable (P w i) := by
    apply ((transform f).integrable.norm.const_mul D).mono'
    · exact ((hw.comp (continuous_const.add scale_continuous)).mul
        (transform f).continuous).aestronglyMeasurable
    filter_upwards with x
    exact (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right (hd _) (norm_nonneg _))
  have hi₁ := hi p h₁ B hp
  have hi₂ := hi q h₂ C hq
  let F (i : ι) := fun x => P p i x - P q i x
  have hm : ∀ᶠ i in l, AEStronglyMeasurable (F i) volume :=
    Eventually.of_forall fun i => ((hi₁ i).sub (hi₂ i)).1
  have hb : ∀ᶠ i in l, ∀ᵐ x ∂volume, ‖F i x‖ ≤ (B+C) * ‖transform f x‖ := by
    refine Eventually.of_forall fun i => ae_of_all _ fun x => ?_
    apply (norm_sub_le _ _).trans
    dsimp only [P]
    rw [norm_mul,norm_mul,← add_mul]
    exact mul_le_mul_of_nonneg_right (add_le_add (hp _) (hq _)) (norm_nonneg _)
  have hl : ∀ᵐ x ∂volume, Tendsto (fun i => F i x) l (𝓝 (0:ℂ)) := by
    filter_upwards with x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [he (scale x)] with i h
    simp only [F,P,h,sub_self]
  have h := tendsto_integral_filter_of_dominated_convergence _ hm hb
    ((transform f).integrable.norm.const_mul (B+C)) hl
  rw [integral_zero] at h
  exact h.congr fun i => integral_sub (hi₁ i) (hi₂ i)

lemma smooth_limit [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : Law M u μ) (k : Law M a ν) (hv : Regular M v) (hb : Regular M b)
    (he : Exchange M u v a b l z) (f : Test) :
    Tendsto (fun i => filtered h v f (z i) - filtered k b (fun p => f (-p)) (-(z i))) l
      (𝓝 0) := by
  simp_rw [← direct,← reversed]
  exact read_difference f (pair_cont u hv) ((pair_cont a hb).comp continuous_neg)
    (pair_le M u v) (fun x => pair_le M a b (-x)) he

end TensorWightman.QFT.Cluster
end
end

section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Cluster
open Profile Last Last.Bochner
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v a b : E}
variable {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {z : ι → H4}

lemma forward_pos {p : H4} (hp : p ∈ futureSet) : 0 < p 3 ↔ p ≠ 0 := by
  constructor
  · rintro h rfl
    simp at h
  intro h
  by_contra! he
  change ‖spatial p‖ ≤ p 3 at hp
  have hz := norm_eq_zero.mp (le_antisymm (hp.trans he) (norm_nonneg _))
  apply h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hz
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hz
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hz
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact le_antisymm he ((norm_nonneg _).trans hp)

lemma positive_tests :
    ∃ f : ℕ → Test, (∀ n p, ‖f n p‖ ≤ 1) ∧ ∀ p ∈ futureSet,
      Tendsto (fun n => f n p) atTop (𝓝 (mark ({0} : Set H4)ᶜ p)) ∧
      Tendsto (fun n => f n (-p)) atTop (𝓝 (mark ∅ p)) := by
  let U := {p : H4 | 0 < p 3}
  have ho : IsOpen U := isOpen_lt continuous_const (show Continuous (fun p : H4 => p 3) by fun_prop)
  obtain ⟨a,ha,hc,hb,hl⟩ := approximate ho
  let f (n : ℕ) := testOfCompact (Complex.ofReal ∘ a n) (Complex.ofRealCLM.contDiff.comp (ha n))
    ((hc n).comp_left Complex.ofReal_zero)
  refine ⟨f,fun n p => ?_,fun p hp => ?_⟩
  · change ‖(a n p : ℂ)‖ ≤ _
    rw [Complex.norm_real]
    exact hb n p
  have hd (p : H4) : Tendsto (fun n => f n p) atTop (𝓝 (mark U p)) := by
    have he : (↑(U.indicator (1 : H4 → ℝ) p) : ℂ) = mark U p := by
      by_cases h : p ∈ U <;> simp [mark,h]
    rw [← he]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp (hl p)
  constructor
  · have he : mark U p = mark ({0} : Set H4)ᶜ p := by
      by_cases h : p = 0 <;> simp [mark,U,forward_pos hp,h]
    rw [← he]
    exact hd p
  · have hn : -p ∉ U := by
      change ¬ 0 < -(p 3)
      exact not_lt.mpr (neg_nonpos.mpr ((mem_future p).mp hp).1)
    simpa only [mark,indicator_of_notMem hn,indicator_of_notMem (show p ∉ (∅ : Set H4) from by simp)] using! hd (-p)

lemma on_cone (h : μ futureSetᶜ = 0) : ∀ᵐ p ∂μ, p ∈ futureSet :=
  (measure_eq_zero_iff_ae_notMem.mp h).mono fun _ hp => not_not.mp hp

lemma nonzero : MeasurableSet ({0} : Set H4)ᶜ := (measurableSet_singleton _).compl

theorem off_origin [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : Law M u μ) (k : Law M a ν) (hm : μ futureSetᶜ = 0) (hn : ν futureSetᶜ = 0)
    (hv : Regular M v) (hb : Regular M b) (he : Exchange M u v a b l z) :
    Tendsto (fun i => pair M (h.cut nonzero) v (z i)) l (𝓝 0) := by
  obtain ⟨f,hf,ht⟩ := positive_tests
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hd : 0 < ε/3 := by linarith
  have ha := uniform h v (g := fun n p => f n p) nonzero (fun n => (f n).continuous) hf
    ((on_cone hm).mono fun p hp => (ht p hp).1) hd
  have hr := uniform k b (g := fun n p => f n (-p)) MeasurableSet.empty
    (fun n => (f n).continuous.comp continuous_neg) (fun n p => hf n (-p))
    ((on_cone hn).mono fun p hp => (ht p hp).2) hd
  obtain ⟨n,h₁,h₂⟩ := (ha.and hr).exists
  filter_upwards [Metric.tendsto_nhds.mp (smooth_limit h k hv hb he (f n)) _ hd] with i hi
  rw [dist_eq_norm,sub_zero,← dist_eq_norm] at hi
  have h₃ : dist (filtered k b (fun p => f n (-p)) (-(z i))) 0 < ε/3 := by
    simpa only [k.cut_empty,pair,inner_zero_left] using! h₂ (-(z i))
  exact (dist_triangle _ (filtered h v (f n) (z i)) _).trans_lt
    ((add_lt_add (by rw [dist_comm]; exact h₁ (z i))
      ((dist_triangle _ _ _).trans_lt (add_lt_add hi h₃))).trans_le (by linarith))

end TensorWightman.QFT.Cluster
end
end

section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Cluster
open Profile Last Last.Bochner
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v a b : E}
variable {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {z : ι → H4}

lemma origin : MeasurableSet ({0} : Set H4) := measurableSet_singleton _

section Cut
variable [IsFiniteMeasure μ] (h : Law M u μ)

lemma split : h.cut origin + h.cut nonzero = u := by
  apply ext_inner_right ℂ
  intro v
  rw [inner_add_left,h.cross_set,h.cross_set,integral_add_compl origin (h.cross_int v)]
  have h₀ := h.cross_wave v 0
  simpa only [wave_zero,mul_one,M.shift_zero] using! h₀

lemma at_zero (v : E) (x : H4) :
    ⟪h.cut origin,M.shift x v⟫_ℂ = ⟪h.cut origin,v⟫_ℂ := by
  rw [h.cross_translate,h.cross_set]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem origin] with p hp
  rw [mem_singleton_iff] at hp
  simp [hp,wave]

lemma fixed : ∀ x, M.shift x (h.cut origin) = h.cut origin := by
  intro x
  apply ext_inner_right ℂ
  intro v
  rw [M.move_shift,at_zero]

lemma cut_fixed (hu : ∀ x, M.shift x u = u) : h.cut origin = u := by
  have hz : ‖h.cut nonzero‖^2 = 0 := by
    rw [h.cut_norm,measure_compl origin (measure_ne_top _ _),h.atom hu,
      tsub_self,ENNReal.toReal_zero]
  have he := split h
  rwa [norm_eq_zero.mp (sq_eq_zero_iff.mp hz),add_zero] at he

lemma vacuum_cut (o : Vacuum.State E) (ho : ∀ x, M.shift x o.Ω = o.Ω)
    (hu : ∀ v, (∀ x, M.shift x v = v) → ∃ c : ℂ, c • o.Ω = v) :
    h.cut origin = o.P u := by
  have hΩ : Law M o.Ω (Measure.dirac (0:H4)) := by
    intro x
    rw [ho,o.normalized,charFun]
    simp
  obtain ⟨c,hc⟩ := hu _ (fixed h)
  have he := hΩ.symmetric h origin
  rw [cut_fixed hΩ ho,← hc,inner_smul_right,o.normalized,mul_one] at he
  rw [o.project,he,hc]

end Cut

theorem fixed_limit [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : Law M u μ) (k : Law M a ν) (hm : μ futureSetᶜ = 0) (hn : ν futureSetᶜ = 0)
    (hv : Regular M v) (hb : Regular M b) (he : Exchange M u v a b l z) :
    Tendsto (fun i => pair M u v (z i)) l (𝓝 ⟪h.cut origin,v⟫_ℂ) := by
  have ht := (tendsto_const_nhds (x := ⟪h.cut origin,v⟫_ℂ)).add
    (off_origin h k hm hn hv hb he)
  rw [add_zero] at ht
  exact ht.congr fun i => by
    rw [← at_zero h v (z i),pair,pair,← inner_add_left,split]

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

def margin (x : H4) := ‖Last.spatial x‖ - |x 3|

def Escapes (l : Filter ι) (z : ι → H4) := Tendsto (fun i => margin (z i)) l atTop

def extent (x : H4) := ‖Last.spatial x‖ + |x 3|

def spaceMap : H4 →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap {
    toFun := Last.spatial
    map_add' := by intro p q; ext i; fin_cases i <;> rfl
    map_smul' := by intro c p; ext i; fin_cases i <;> rfl }

lemma extent_cont : Continuous extent :=
  spaceMap.continuous.norm.add (show Continuous (fun x : H4 => |x 3|) by fun_prop)

lemma outside_cone {p q : H4} (h : extent p < margin q) : Last.square (p-q) < 0 := by
  have h₁ : |p 3 - q 3| ≤ |p 3| + |q 3| := abs_sub _ _
  have h₂ : ‖spaceMap q‖ - ‖spaceMap p‖ ≤ ‖spaceMap (p-q)‖ := by
    rw [map_sub,norm_sub_rev]
    exact norm_sub_norm_le _ _
  have hc : |(p-q) 3| < ‖Last.spatial (p-q)‖ := by
    change |p 3 - q 3| < ‖spaceMap (p-q)‖
    change ‖spaceMap p‖ + |p 3| < ‖spaceMap q‖ - |q 3| at h
    linarith
  apply sub_neg.mpr
  exact sq_lt_sq.mpr (by rwa [abs_norm])

lemma Escapes.uniform (h : Escapes l z) {K : Set H4} (hk : IsCompact K) :
    ∀ᶠ i in l, ∀ p ∈ K, Last.square (p - z i) < 0 := by
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn extent_cont.continuousOn
  filter_upwards [h.eventually (eventually_gt_atTop B)] with i hi p hp
  exact outside_cone (((le_abs_self _).trans (hB p hp)).trans_lt hi)

lemma shift_support (x : H4) (f : SpaceTest) {p : H4}
    (h : p ∈ tsupport (shiftTest x f)) : p - x ∈ tsupport f := by
  have hs : support (shiftTest x f) ⊆ (fun p => p-x) ⁻¹' tsupport f := by
    intro q hq
    change shiftTest x f q ≠ 0 at hq
    rw [shift_value] at hq
    exact subset_closure (show q-x ∈ support f from hq)
  exact closure_minimal hs (isClosed_closure.preimage (continuous_id.sub continuous_const)) h

lemma shift_compact (x : H4) {f : SpaceTest} (hf : HasCompactSupport ⇑f) :
    HasCompactSupport ⇑(shiftTest x f) := by
  apply (hf.image (show Continuous (fun p => p+x) by fun_prop)).of_isClosed_subset
    isClosed_closure
  exact fun _ hp => ⟨_,shift_support x f hp,sub_add_cancel _ _⟩

lemma Escapes.separate (h : Escapes l z) {f g : SpaceTest} (hf : HasCompactSupport ⇑f)
    (hg : HasCompactSupport ⇑g) (y : H4) :
    ∀ᶠ i in l, Separate f (shiftTest (z i + y) g) := by
  let F (w : H4 × H4) := w.1 - w.2 - y
  have hc : Continuous F := (continuous_fst.sub continuous_snd).sub continuous_const
  filter_upwards [h.uniform ((hf.prod hg).image hc)] with i hi x hx q hq
  have he := hi _ (mem_image_of_mem F (show (x,q-(z i+y)) ∈ tsupport f ×ˢ tsupport g
    from ⟨hx,shift_support _ _ hq⟩))
  rwa [show F (x,q-(z i+y)) - z i = x - q from by dsimp only [F]; abel] at he

def ray (n : ℕ) : H4 := WithLp.toLp 2 ![(n:ℝ),0,0,0]

lemma ray_escapes : Escapes atTop ray := by
  have he (n : ℕ) : margin (ray n) = n := by
    have hs := Last.magnitude (ray n)
    simp [ray] at hs
    change ‖Last.spatial (ray n)‖^2 = (n:ℝ)*n at hs
    rw [margin,show ray n 3 = 0 from rfl,abs_zero,sub_zero]
    nlinarith [norm_nonneg (Last.spatial (ray n)),Nat.cast_nonneg (α := ℝ) n]
  exact tendsto_natCast_atTop_atTop.congr (fun n => (he n).symm)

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
variable {L : Type}

def Compact (p : Words L) := ∀ a ∈ p, HasCompactSupport ⇑a.2

lemma compact_cons {a : L × SpaceTest} {p : Words L} :
    Compact (a::p) ↔ HasCompactSupport ⇑a.2 ∧ Compact p := by
  simp [Compact]

variable [AddCommGroup L] [Module ℂ L] {W : Functionals L}

lemma compact_dagger (W : Functionals L) {p : Words L} (hp : Compact p) :
    Compact (dagger W.A p) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  have h := hp b (List.mem_reverse.mp hb)
  change HasCompactSupport ((starRingEnd ℂ) ∘ ⇑b.2)
  exact h.comp_left (map_zero (starRingEnd ℂ))

lemma dagger_twice (W : Functionals L) (p : Words L) : dagger W.A (dagger W.A p) = p := by
  simp [dagger,← List.map_reverse,List.map_map,comp_def,show ∀ i, W.A (W.A i) = i from W.involution,Corr.adj_involutive]

lemma shift_adj (x : H4) (f : SpaceTest) : Corr.adj (shiftTest x f) = shiftTest x (Corr.adj f) := by
  apply SchwartzMap.ext
  intro y
  rw [Corr.adj_apply,shift_value,shift_value,Corr.adj_apply]

lemma shift_dagger (W : Functionals L) (x : H4) (p : Words L) :
    dagger W.A (shiftWord x p) = shiftWord x (dagger W.A p) := by
  simp only [dagger,shiftWord,← List.map_reverse,List.map_map,comp_def,shift_adj]

variable (h : W.Local) (hz : Escapes l z)
include h hz

lemma swap_letter {a : L × SpaceTest} {r : Words L} (ha : HasCompactSupport ⇑a.2)
    (hr : Compact r) (y : H4) :
    ∀ᶠ i in l, ∀ p q : Words L,
      W.W (p ++ a :: (shiftWord (z i+y) r ++ q)) =
        W.W (p ++ shiftWord (z i+y) r ++ a :: q) := by
  rcases a with ⟨j,f⟩
  induction r with
  | nil => exact Eventually.of_forall fun _ p q => by simp [shiftWord]
  | cons b r ih =>
    rcases b with ⟨k,g⟩
    obtain ⟨hg,hr⟩ := compact_cons.mp hr
    filter_upwards [hz.separate ha hg y,ih hr] with i hi hj p q
    rw [shift_cons,List.cons_append,h j k _ _ ha (shift_compact _ hg) hi]
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using!
      hj (p ++ [(k,shiftTest (z i+y) g)]) q

theorem swap_blocks {a r : Words L} (ha : Compact a) (hr : Compact r) (y : H4) :
    ∀ᶠ i in l, ∀ p : Words L,
      W.W (p ++ a ++ shiftWord (z i+y) r) = W.W (p ++ shiftWord (z i+y) r ++ a) := by
  induction a with
  | nil => exact Eventually.of_forall fun _ p => by simp
  | cons b a ih =>
    obtain ⟨hb,ha⟩ := compact_cons.mp ha
    filter_upwards [ih ha,swap_letter h hz hb hr y] with i hi hj p
    have h₁ := hi (p ++ [b])
    have h₂ := hj p a
    simp only [List.append_assoc,List.cons_append,List.nil_append] at h₁ h₂ ⊢
    exact h₁.trans h₂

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

structure WordSystem (M : Motion E) (V : Cyclic W.kernel E) : Prop where
  translate : ∀ x j, M.shift x (V.ket j) = V.ket (shiftWord x j)
  locality : W.Local
  forward : ∀ j, SpectralZero (W.coefficient j j) futureSetᶜ

namespace WordSystem
variable (s : WordSystem M V)
include s

omit [CompleteSpace E] in
lemma coefficient (p q : Words L) : pair M (V.ket p) (V.ket q) = W.coefficient p q := by
  funext x
  rw [pair,s.translate,V.gram]
  rfl

omit [CompleteSpace E] in
lemma regular (u : E) : Regular M u := by
  apply V.total.regular
  intro j
  exact (show Continuous (pair M (V.ket j) (V.ket j)) from
    (s.coefficient j j).symm ▸ W.continuous_coefficient _ _).continuousAt

omit [CompleteSpace E] in
lemma fixes (x : H4) : M.shift x V.vacuum.Ω = V.vacuum.Ω := s.translate x []

omit [CompleteSpace E] in
lemma exchange (hz : Escapes l z) {p q : Words L} (hp : Compact p) (hq : Compact q) :
    Exchange M (V.ket p) (V.ket q) (V.ket (dagger W.A q)) (V.ket (dagger W.A p)) l z := by
  intro y
  filter_upwards [swap_blocks s.locality hz (compact_dagger W hp) hq y] with i hi
  rw [pair,pair,← M.move_shift (z i + y)]
  rw [s.translate,s.translate,V.gram,V.gram,Functionals.kernel,Functionals.kernel,
    shift_dagger,dagger_twice]
  exact hi []

lemma support (p : Words L) : (s.regular (V.ket p)).lawMeasure futureSetᶜ = 0 := by
  apply ((s.regular _).spectral_zero_iff Last.future_closed.isOpen_compl).mp
  change SpectralZero (pair M (V.ket p) (V.ket p)) _
  rw [s.coefficient]
  exact s.forward p

lemma compact_limit [l.IsCountablyGenerated] (hz : Escapes l z)
    {p q : Words L} (hp : Compact p) (hq : Compact q) :
    Tendsto (fun i => ⟪V.ket p,M.shift (z i) (V.ket q)⟫_ℂ) l
      (𝓝 ⟪((s.regular (V.ket p)).bochner.cut origin),V.ket q⟫_ℂ) :=
  fixed_limit (s.regular _).bochner (s.regular _).bochner (s.support _) (s.support _)
    (s.regular _) (s.regular _) (s.exchange hz hp hq)

end WordSystem

end TensorWightman.QFT.Cluster
end
end

section
/-! Compactly smeared words are total. Only one test at a time
must be approximated in the Schwartz topology. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Cluster
open Profile Last Last.Bochner
open Reconstruction Wightman
open Corr (SpaceTest)
variable {ι : Type} {l : Filter ι} {z : ι → H4}
variable {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {M : Motion E} {V : Cyclic W.kernel E}
open Wightman.FieldsOn

variable (V)

def vary (p r : Words L) (i : L) : SpaceTest →ₗ[ℂ] E where
  toFun f := V.ket (p ++ (i,f)::r)
  map_add' f g := by
    apply V.test
    intro a
    simp only [inner_add_right,V.gram,Functionals.kernel,← List.append_assoc,W.at_slot,map_add]
  map_smul' c f := by
    apply V.test
    intro a
    simp only [RingHom.id_apply,inner_smul_right,V.gram,Functionals.kernel,
      ← List.append_assoc,W.at_slot,_root_.map_smul,smul_eq_mul]

lemma vary_continuous (p r : Words L) (i : L) : Continuous (vary V p r i) := by
  apply Products.strong (D := V.domain) V.total
  refine V.induction (fun v => Continuous (fun f => ⟪(v : E),vary V p r i f⟫_ℂ))
    ?_ ?_ ?_ ?_
  · intro a
    change Continuous (fun f => ⟪V.ket a,V.ket (p ++ (i,f)::r)⟫_ℂ)
    simp only [V.gram,Functionals.kernel,← List.append_assoc]
    exact W.tempered _ _ _
  · simp
    exact continuous_const
  · intro a b ha hb
    simp only [Submodule.coe_add,inner_add_left]
    exact ha.add hb
  · intro c a ha
    simp only [Submodule.coe_smul_of_tower,inner_smul_left]
    exact continuous_const.mul ha

lemma compact_extend {D : Set E} (hc : IsClosed D)
    (hh : ∀ p : Words L, Compact p → V.ket p ∈ D) (r : Words L) : V.ket r ∈ D := by
  suffices ∀ p : Words L, Compact p → V.ket (p ++ r) ∈ D from this [] (by simp [Compact])
  induction r with
  | nil => simpa using! hh
  | cons a r ih =>
    rcases a with ⟨i,f⟩
    intro p hp
    apply hc.mem_of_tendsto ((vary_continuous V p r i).continuousAt.tendsto.comp (truncate_limit f))
    refine Eventually.of_forall fun R => ?_
    have ht : Compact (p ++ [(i,truncateTest f R)]) := by
      intro b hb
      rcases List.mem_append.mp hb with h|h
      · exact hp b h
      · rw [List.mem_singleton.mp h]
        exact Carriers.compact f R
    have hv := ih _ ht
    rw [List.append_assoc] at hv
    exact hv

lemma span_extend {D : Set E} (hD : IsClosed D)
    (hw : ∀ p : Words L, Compact p → V.ket p ∈ D) (hz : (0:E) ∈ D)
    (ha : ∀ x y, x ∈ D → y ∈ D → x+y ∈ D)
    (hs : ∀ c : ℂ, ∀ x ∈ D, c • x ∈ D) : ∀ u : E, u ∈ D := by
  intro u
  refine closure_minimal ?_ hD (V.total u)
  intro v hv
  refine TensorWightman.span_induction (p := fun v => v ∈ D) hv ?_ hz ha hs
  rintro _ ⟨p,rfl⟩
  exact compact_extend V hD hw p

end TensorWightman.QFT.Cluster
end
end

section
/-! Uniform isometric bounds extend the projected cluster limit to
the full Hilbert space, in each variable successively. -/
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

omit [CompleteSpace E] in
lemma closed_left (M : Motion E) (v : E) (P : E →L[ℂ] E) :
    IsClosed {u | Tendsto (fun i => ⟪u,M.shift (z i) v⟫_ℂ) l (𝓝 ⟪P u,v⟫_ℂ)} := by
  have he : Equicontinuous (fun i u => ⟪u,M.shift (z i) v⟫_ℂ) := by
    apply Metric.equicontinuous_of_continuity_modulus (fun t => t * ‖v‖)
    · simpa using! (tendsto_id (x := 𝓝 (0:ℝ))).mul (tendsto_const_nhds (x := ‖v‖))
    intro u w i
    rw [dist_eq_norm,← inner_sub_left,dist_eq_norm]
    exact (norm_inner_le_norm _ _).trans_eq (by rw [M.shift_norm])
  exact he.isClosed_setOfPred_tendsto (P.continuous.inner continuous_const)

omit [CompleteSpace E] in
lemma closed_right (M : Motion E) (u : E) (P : E →L[ℂ] E) :
    IsClosed {v | Tendsto (fun i => ⟪u,M.shift (z i) v⟫_ℂ) l (𝓝 ⟪P u,v⟫_ℂ)} := by
  have he : Equicontinuous (fun i v => ⟪u,M.shift (z i) v⟫_ℂ) := by
    apply Metric.equicontinuous_of_continuity_modulus (fun t => ‖u‖ * t)
    · simpa using! (tendsto_const_nhds (x := ‖u‖)).mul (tendsto_id (x := 𝓝 (0:ℝ)))
    intro v w i
    rw [dist_eq_norm,← inner_sub_right,← map_sub,dist_eq_norm]
    exact (norm_inner_le_norm _ _).trans_eq (by rw [M.shift_norm])
  exact he.isClosed_setOfPred_tendsto (continuous_const.inner continuous_id)

namespace WordSystem
variable (s : WordSystem M V)

/-- The zero-momentum spectral projection is available before choosing
a normalized invariant vector or assuming uniqueness. -/
def P (s : WordSystem M V) := (Bochner.laws s.regular).P {0}

lemma applied (u : E) : s.P u = (s.regular u).bochner.cut origin :=
  (Bochner.laws s.regular).P_apply origin u

variable [l.IsCountablyGenerated] (hz : Escapes l z)
include hz

lemma right {p : Words L} (hp : Compact p) (v : E) :
    Tendsto (fun i => ⟪V.ket p,M.shift (z i) v⟫_ℂ) l (𝓝 ⟪s.P (V.ket p),v⟫_ℂ) := by
  refine span_extend V (closed_right (l := l) (z := z) M (V.ket p) s.P) ?_ ?_ ?_ ?_ v
  · intro q hq
    rw [mem_ofPred_eq,s.applied]
    exact s.compact_limit hz hp hq
  · simp only [mem_ofPred_eq,map_zero,inner_zero_right]
    exact tendsto_const_nhds
  · intro a b ha hb
    simp only [mem_ofPred_eq,map_add,inner_add_right] at ha hb ⊢
    exact ha.add hb
  · intro c a ha
    simp only [mem_ofPred_eq,_root_.map_smul,inner_smul_right] at ha ⊢
    exact tendsto_const_nhds.mul ha

theorem limit (u v : E) :
    Tendsto (fun i => ⟪u,M.shift (z i) v⟫_ℂ) l (𝓝 ⟪s.P u,v⟫_ℂ) := by
  refine span_extend V (closed_left (l := l) (z := z) M v s.P) ?_ ?_ ?_ ?_ u
  · exact fun _ hp => s.right hz hp v
  · simp only [mem_ofPred_eq,map_zero,inner_zero_left]
    exact tendsto_const_nhds
  · intro a b ha hb
    simp only [mem_ofPred_eq,map_add,inner_add_left] at ha hb ⊢
    exact ha.add hb
  · intro c a ha
    simp only [mem_ofPred_eq,_root_.map_smul,inner_smul_left] at ha ⊢
    exact tendsto_const_nhds.mul ha

end WordSystem

end TensorWightman.QFT.Cluster
end
end

section
/-! Diagonal tests on compact words suffice to identify the entire
fixed subspace. This is an exact criterion, including degenerate
vacua before the tests are imposed. -/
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

namespace WordSystem
variable (s : WordSystem M V)
include s

lemma self (u v : E) : ⟪s.P u,v⟫_ℂ = ⟪u,s.P v⟫_ℂ := by
  rw [s.applied,s.applied]
  exact (s.regular u).bochner.symmetric (s.regular v).bochner origin

lemma projection (u : E) : s.P (s.P u) = s.P u := by
  have he := (Bochner.laws s.regular).multiply origin origin u
  rwa [inter_self] at he

lemma projects_fixed (u : E) (hu : ∀ x, M.shift x u = u) : s.P u = u := by
  rw [s.applied,cut_fixed _ hu]

lemma fixes_vacuum : s.P V.vacuum.Ω = V.vacuum.Ω := s.projects_fixed _ s.fixes

lemma only_if (u : E)
    (hd : ⟪s.P u,u⟫_ℂ = ⟪u,V.vacuum.Ω⟫_ℂ * ⟪V.vacuum.Ω,u⟫_ℂ) :
    s.P u = V.vacuum.P u := by
  have he : ⟪V.vacuum.Ω,s.P u⟫_ℂ = ⟪V.vacuum.Ω,u⟫_ℂ := by
    rw [← s.self,s.fixes_vacuum]
  have he' : ⟪s.P u,V.vacuum.Ω⟫_ℂ = ⟪u,V.vacuum.Ω⟫_ℂ := by
    rw [s.self,s.fixes_vacuum]
  have hh : ⟪s.P u,s.P u⟫_ℂ = ⟪s.P u,u⟫_ℂ := by rw [← s.self,s.projection]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_left,inner_sub_right,inner_sub_right,V.vacuum.project,inner_smul_right,
    inner_smul_left,inner_smul_left,inner_smul_right,hh,hd,he,he',V.vacuum.normalized,
    inner_conj_symm]
  ring

def Simple (M : Motion E) (V : Cyclic W.kernel E) :=
  ∀ u, (∀ x, M.shift x u = u) → ∃ c : ℂ, c • V.vacuum.Ω = u

lemma diagonal_iff : Simple M V ↔ ∀ p : Words L, Compact p →
    ⟪s.P (V.ket p),V.ket p⟫_ℂ = conj (W.W p) * W.W p := by
  have hV (p : Words L) : ⟪V.vacuum.Ω,V.ket p⟫_ℂ = W.W p := V.gram [] p
  constructor
  · intro h p _
    rw [s.applied,vacuum_cut _ V.vacuum s.fixes h,V.vacuum.project,inner_smul_left,hV]
  · intro h u hu
    have he : ∀ v : E, s.P v = V.vacuum.P v := by
      refine span_extend V (D := {u | s.P u = V.vacuum.P u}) (isClosed_eq s.P.continuous V.vacuum.P.continuous) ?_ ?_ ?_ ?_
      · intro p hp
        apply s.only_if
        rw [← inner_conj_symm _ V.vacuum.Ω,hV,h p hp]
      · simp
      · intro v w hv hw
        simp only [mem_ofPred_eq] at hv hw ⊢
        rw [map_add,map_add,hv,hw]
      · intro c v hv
        simp only [mem_ofPred_eq] at hv ⊢
        rw [_root_.map_smul,_root_.map_smul,hv]
    refine ⟨⟪V.vacuum.Ω,u⟫_ℂ,?_⟩
    rw [← V.vacuum.project,← he,s.projects_fixed u hu]

lemma factorization [l.IsCountablyGenerated] (hs : Simple M V) (hz : Escapes l z) (u v : E) :
    Tendsto (fun i => ⟪u,M.shift (z i) v⟫_ℂ) l (𝓝 (⟪u,V.vacuum.Ω⟫_ℂ * ⟪V.vacuum.Ω,v⟫_ℂ)) := by
  have ht := s.limit hz u v
  rwa [s.applied,vacuum_cut _ V.vacuum s.fixes hs,V.vacuum.project,
    inner_smul_left,inner_conj_symm] at ht

end WordSystem

end TensorWightman.QFT.Cluster
end
end
