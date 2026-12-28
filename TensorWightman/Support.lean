module

public import TensorWightman.Kernel

@[expose] public section

/-! Separate spectral filters and joint support in the forward cone. -/
section
/-! Smooth filtering of a translation matrix element. Only the
diagonal spectral law is assumed. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Spectral
open Profile
open Modulation (Test hat)
open PVM.Family (averaged char_norm char_meas)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (s : Spectral E)

lemma ae_cone (v : E) : ∀ᵐ p ∂s.P.μ v, p ∈ cone := by
  rw [ae_iff]
  change s.P.μ v coneᶜ = 0
  have h := s.P.diag coneᶜ (closed_cone.measurableSet.compl) v
  rw [s.positive,zero_apply,inner_zero_right,Complex.ofReal_eq_zero] at h
  exact ((ENNReal.toReal_eq_zero_iff _).mp h).resolve_right (measure_ne_top _ _)

def diag (g : Test) (v : E) (a : H4) := hat g a * ⟪v,s.A.T (dual a) v⟫_ℂ

lemma diag_zero (g : Test) (hg : ∀ p ∈ cone, g p = 0) (v : E) : ∫ a, s.diag g v a = 0 := by
  have he := averaged (μ := s.P.μ v) measurable_id (measurable_const (a := (1:ℂ)))
    (integrable_const _) g
  simp only [id_eq,mul_one] at he
  have h : (∫ p, g p ∂s.P.μ v) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [s.ae_cone v] with p hp
    exact hg p hp
  simp only [diag,← s.coefficients v _,coeff]
  exact he.symm.trans h

lemma diag_int (g : Test) (v : E) : Integrable (s.diag g v) volume := by
  let μ := s.P.μ v
  have hi : Integrable (fun x : Four × H4 => character (dual x.2) x.1 * hat g x.2)
      (μ.prod volume) := by
    apply (((integrable_const (μ := s.P.μ v) (1:ℝ))).mul_prod
      ((hat g).integrable (μ := volume)).norm).mono'
    · exact (char_meas.mul ((hat g).continuous.measurable.comp measurable_snd)).aestronglyMeasurable
    · filter_upwards with x
      rw [norm_mul,char_norm]
  apply hi.integral_prod_right.congr
  filter_upwards with a
  rw [diag,← s.coefficients v _,coeff,integral_mul_const,mul_comm]

lemma polar (g : Test) (u v : E) (a : H4) :
    hat g a * ⟪u,s.A.T (dual a) v⟫_ℂ =
      (4:ℂ)⁻¹ * ((s.diag g (u+v) a - s.diag g (u-v) a) - Complex.I *
        (s.diag g (u+Complex.I • v) a - s.diag g (u-Complex.I • v) a)) := by
  simp only [diag,map_add,map_sub,_root_.map_smul,inner_add_left,inner_add_right,
    inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,Complex.conj_I]
  linear_combination (norm := ring) (hat g a * ⟪u,s.A.T (dual a) v⟫_ℂ / 2 -
    hat g a * ⟪v,s.A.T (dual a) u⟫_ℂ / 2) * Complex.I_mul_I

theorem filtered_zero (g : Test) (hg : ∀ p ∈ cone, g p = 0) (u v : E) :
    (∫ a : H4, hat g a * ⟪u,s.A.T (dual a) v⟫_ℂ) = 0 := by
  simp_rw [s.polar g u v]
  have hs (x y : E) : Integrable (fun a => s.diag g x a - s.diag g y a) volume :=
    (s.diag_int g x).sub (s.diag_int g y)
  rw [integral_const_mul,integral_sub (hs _ _) ((hs _ _).const_mul Complex.I),
    integral_sub (s.diag_int g _) (s.diag_int g _),integral_const_mul,
    integral_sub (s.diag_int g _) (s.diag_int g _)]
  simp only [s.diag_zero g hg,sub_zero,mul_zero]

end TensorWightman.QFT.Spectral
end
end

section
/-! The Fourier phase of a single gap translates the fields in
the suffix. Translation acts trivially on ordinary tensor labels. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Wightman.System
open Corr (SpaceTest fromMom forward)
open Profile Tube
open Modulation (Test)
open SchwartzIntegral (sn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : System d L} {n : ℕ}

open Last (pos)
open Modulation (translate translate_apply)

def Fixed (W : System d L) := ∀ (x : H4) i, W.onLabels (d.M.pureTranslation x) i = i

lemma test_translate (W : System d L) (a : H4) (f : Test) :
    W.onTests (d.M.pureTranslation (pos (dual a))) (smear f) = smear (Modulation.translate a f) := by
  let g := d.M.pureTranslation (pos (dual a))
  let h := W.onTests g (smear f)
  have hx (x : H4) : original h (x + coords (dual a)) = fromMom f x := by
    rw [original_apply,← translate_image d]
    exact (W.tests g (smear f) _).trans (by
      rw [smear,ContinuousLinearMap.comp_apply,adapt_apply,Wightman.ordered.apply_symm_apply])
  have he : forward (original h) = Modulation.translate a f := by
    apply SchwartzMap.ext
    intro p
    rw [Corr.transform_translate _ hx,Corr.left,translate_apply]
  change h = adapt (fromMom _)
  rw [← he,Corr.right,adapt_original]

lemma translate_letters (hw : W.Fixed) (a : H4) (i : Fin n → L) (f : Fin n → Test) :
    (W.letters i (smear ∘ (Modulation.translate a ∘ f)) : E) =
    d.spectral.A.T (dual a) (W.letters i (smear ∘ f) : E) := by
  let g := d.M.pureTranslation (pos (dual a))
  induction n with
  | zero =>
    simp only [letters,List.ofFn_zero,word]
    exact (W.fixes g).symm
  | succ n ih =>
    rw [W.cons,W.cons]
    change _ = d.M.onStates g (W.field (i 0) (smear (f 0)) _ : E)
    have hv : (⟨d.M.onStates g (W.letters (Fin.tail i) (smear ∘ Fin.tail f)),
        W.invariant g (W.letters _ _).2⟩ : W.domain) =
      W.letters (Fin.tail i) (smear ∘ (Modulation.translate a ∘ Fin.tail f)) :=
      Subtype.ext (ih (Fin.tail i) (Fin.tail f)).symm
    change _ = d.M.onStates g (W.field (i 0) (smear (f 0))
      (W.letters (Fin.tail i) (smear ∘ Fin.tail f)) : E)
    rw [W.covariance,hv]
    dsimp only [g]
    rw [hw (pos (dual a)) _,W.test_translate]
    rfl

lemma char_comm (x y : Four) : character x y = character y x := by
  rw [character,character,Mass.m_comm]

lemma sum_phase (p : Points n) (q : Four) :
    character q (∑ i, p i) = ∏ i, character q (p i) := by
  induction n with
  | zero => simp [character,mink,Pairing.dot]
  | succ n ih =>
    rw [Fin.sum_univ_succ,Fin.prod_univ_succ,char_comm,Corr.character_add,char_comm _ q,
      char_comm _ q]
    exact congrArg _ (ih (Fin.tail p))

lemma shifted (f : Fin n → Test) (p : Points n) (a : H4) :
    Lists.simple (Modulation.translate a ∘ f) p =
      character (dual a) (∑ i, p i) * Lists.simple f p := by
  simp only [Lists.simple_eval,comp_apply,translate_apply,sum_phase,Finset.prod_mul_distrib]

lemma suffix (hw : W.Fixed) (i : Fin n → L) (f : Fin n → Test) (k : Fin n) (w : W.domain) :
    ∃ u v : E, ∀ a : H4, ∃ f' : Fin n → Test,
      (∀ p, Lists.simple f' p =
        character (dual a) (Lists.sums p k) * Lists.simple f p) ∧
      ⟪(w:E), (W.letters i (smear ∘ f') : E)⟫_ℂ = ⟪u,d.spectral.A.T (dual a) v⟫_ℂ := by
  induction n generalizing w with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) k
    · refine ⟨w,W.letters i (smear ∘ f), fun a =>
        ⟨Modulation.translate a ∘ f, fun p => ?_,?_⟩⟩
      · rw [Lists.sums_zero,shifted]
      rw [translate_letters hw]
    · let B := W.empty.push (i 0) (smear (f 0))
      obtain ⟨u,v,h⟩ := ih (Fin.tail i) (Fin.tail f) j (B.star w)
      refine ⟨u,v,fun a => ?_⟩
      obtain ⟨g,hg,he⟩ := h a
      refine ⟨Fin.cons (f 0) g,fun p => ?_,?_⟩
      · rw [Lists.simple_cons,Lists.sums_succ]
        change f 0 (p 0) * Lists.simple g (Fin.tail p) =
          _ * (f 0 (p 0) * Lists.simple (Fin.tail f) (Fin.tail p))
        rw [hg,mul_left_comm]
      · rw [W.cons]
        have ht : Fin.tail (smear ∘ Fin.cons (f 0) g) = smear ∘ g := by
          funext m
          simp [Fin.tail]
        rw [ht,comp_apply,Fin.cons_zero]
        exact (B.pair' _ _).trans he

end TensorWightman.QFT.Wightman.System
end
end

section
/-! Each momentum gap of every vector distribution is supported
in the actual closed forward light cone, including its apex. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Wightman.System
open Corr (SpaceTest fromMom forward)
open Profile Tube
open Modulation (Test)
open SchwartzIntegral (sn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : System d L} {n : ℕ}

open Modulation (shift Pure hat)
open Insertion (Bump)
open Residual (Form)
def smooth (h : Bump) : Test :=
  testOfCompact (Complex.ofRealCLM ∘ h.val)
    (Complex.ofRealCLM.contDiff.comp (Residual.cutoff_smooth h.K h.pos))
    (h.support.comp_left (map_zero Complex.ofRealCLM))

def pick (k : Fin n) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Four) k

def key (k : Fin n) : H4 →L[ℝ] Form (Points n) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun a => (Residual.waves coords a).comp (pick k)
    map_add' := by intro a b; rw [map_add]; rfl
    map_smul' := by intro r a; rw [_root_.map_smul]; rfl }

lemma pure_key (k : Fin n) : Pure (key k) := fun a p => Residual.waves_re coords a (p k)

lemma shift_apply (k : Fin n) (F : RawTest n) (a : H4) (p : Points n) :
    shift (K := key k) (pure_key k) F a p = character (dual a) (p k) * F p := by
  rw [← phase]
  rfl

lemma filter_formula (k : Fin n) (F : RawTest n) (h : Bump) (T : RawTest n →L[ℂ] ℂ) :
    T (h.apply (pick k) F) =
      ∫ a : H4, hat (smooth h) a * T (shift (K := key k) (pure_key k) F a) := by
  have he :
      (Modulation.summable (K := key k) (pure_key k) (hat (smooth h)) F volume).test =
        h.apply (pick k) F := by
    apply SchwartzMap.ext
    intro p
    change (∫ a : H4, (hat (smooth h) a • shift (K := key k) (pure_key k) F a) p) = _
    rw [Insertion.Bump.apply_eq,Complex.real_smul]
    change _ = smooth h (p k) * F p
    rw [← Modulation.inversion (smooth h) (p k),← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with a
    rw [smul_apply,shift_apply,smul_eq_mul]
    ring
  rw [← he,SchwartzIntegral.interchange]
  apply integral_congr_ae
  filter_upwards with a
  rw [_root_.map_smul,smul_eq_mul]

lemma matrix (hw : W.Fixed) (i : Fin n → L) (k : Fin n) (w : W.domain)
    (f : Fin n → Test) :
    ∃ u v : E, ∀ a : H4,
      ⟪(w:E),W.momentum i (shift (K := key k) (pure_key k) (Lists.elementary f) a)⟫_ℂ =
      ⟪u,d.spectral.A.T (dual a) v⟫_ℂ := by
  obtain ⟨u,v,h⟩ := suffix hw i f k w
  refine ⟨u,v,fun a => ?_⟩
  obtain ⟨g,hg,hv⟩ := h a
  have he : Lists.pull n (shift (K := key k) (pure_key k) (Lists.elementary f) a) =
      Lists.simple g := by
    apply SchwartzMap.ext
    intro p
    change shift (K := key k) (pure_key k) (Lists.elementary f) a (Lists.gaps n p) = _
    rw [shift_apply,hg]
    change _ * Lists.simple f ((Lists.gaps n).symm (Lists.gaps n p)) = _
    rw [(Lists.gaps n).symm_apply_apply]
    rfl
  rw [momentum,ContinuousLinearMap.comp_apply,he,W.product]
  exact hv

lemma gap_filter (hw : W.Fixed) (i : Fin n → L) (k : Fin n) (w : W.domain)
    (h : Bump) (hh : ∀ p ∈ cone, h.val p = 0) (f : Fin n → Test) :
    Cone.scalar (W.momentum i) w (h.apply (pick k) (Lists.elementary f)) = 0 := by
  obtain ⟨u,v,hv⟩ := matrix hw i k w f
  have hg (p) (hp : p ∈ cone) : smooth h p = 0 := by
    change (h.val p : ℂ) = 0
    rw [hh p hp,Complex.ofReal_zero]
  rw [filter_formula]
  exact (integral_congr_ae (ae_of_all _ (fun a => congrArg
    (fun z => hat (smooth h) a * z) (hv a)))).trans (d.spectral.filtered_zero _ hg u v)

lemma gap_support (hw : W.Fixed) (i : Fin n → L) (k : Fin n) (w : W.domain) :
    Carriers.OnCompact ((pick k) ⁻¹' cone) (Cone.scalar (W.momentum i) w) := by
  apply Insertion.extend_zero (Lists.elem_dense n) _ _ closed_cone
  intro h hh F hF
  refine TensorWightman.span_induction (p := fun z => Cone.scalar (W.momentum i) w (h.apply (pick k) z) = 0) hF ?_ ?_ ?_ ?_
  · rintro _ ⟨f,rfl⟩
    exact gap_filter hw i k w h hh f
  · simp
  · intro x y hx hy
    rw [map_add,map_add,hx,hy,add_zero]
  · intro c x hx
    have hc : h.apply (pick k) (c • x) = c • h.apply (pick k) x := by
      apply SchwartzMap.ext
      intro p
      rw [Insertion.Bump.apply_eq,smul_apply,smul_apply,
        Insertion.Bump.apply_eq,smul_comm]
    rw [hc,_root_.map_smul,hx,smul_zero]

theorem causal_support (hw : W.Fixed) (i : Fin n → L) (v : E) :
    Carriers.OnCompact (causal n) (Cone.scalar (W.momentum i) v) := by
  intro F hc hz
  have hcl : IsClosed {w : E | ⟪w,W.momentum i F⟫_ℂ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  refine closure_minimal (s := (W.domain : Set E)) ?_ hcl (W.dense v)
  intro w hw'
  let B (k : Fin n) := (pick k) ⁻¹' cone
  have hB (k : Fin n) : IsClosed (B k) := closed_cone.preimage (pick k).continuous
  exact Insertion.all_inter Finset.univ hB
    (fun k => gap_support hw i k ⟨w,hw'⟩) F hc (fun p hp => hz p (fun k => hp k (Finset.mem_univ k)))

end TensorWightman.QFT.Wightman.System
end
end

section
/-! Euclidean ordered vectors from the common domain. The spatial
sign is changed once, because Cone.exponent pairs with lower indices. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Wightman.System
open Corr (SpaceTest fromMom forward)
open Profile Tube
open Modulation (Test)
open SchwartzIntegral (sn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : System d L} {n : ℕ}

def lower (n : ℕ) : Points n ≃L[ℝ] Points n :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun p i => ((p i).1,-(p i).2)
    invFun := fun p i => ((p i).1,-(p i).2)
    left_inv := by intro p; ext i <;> simp
    right_inv := by intro p; ext i <;> simp
    map_add' := by intro p q; ext i <;> simp [add_comm]
    map_smul' := by intro r p; ext i <;> simp }

def flip (n : ℕ) : RawTest n →L[ℂ] RawTest n :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (lower n)
def distribution (W : System d L) (i : Fin n → L) : Cone.Distribution E n :=
  (W.momentum i).comp (flip n)

lemma flip_flip (F : RawTest n) : flip n (flip n F) = F := by
  apply SchwartzMap.ext
  intro p
  exact congrArg F ((lower n).symm_apply_apply p)

lemma on_products (W : System d L) (i : Fin n → L) (f : Fin n → Test) :
    W.distribution i (flip n (Lists.elementary f)) = (W.letters i (smear ∘ f) : E) := by
  rw [distribution,ContinuousLinearMap.comp_apply,flip_flip,W.on_elements]

theorem support (hw : W.Fixed) (i : Fin n → L) (u : E) :
    Carriers.OnCompact (causal n) (Cone.scalar (W.distribution i) u) := by
  intro F hc hz
  apply causal_support hw i u (flip n F) (hc.comp_homeomorph (lower n).toHomeomorph)
  intro p hp
  have hh : lower n p ∈ causal n := fun j => Corr.down_future (hp j) 0
  exact (hz _ hh).comp_tendsto ((lower n).continuous.tendsto p)

theorem spectral (hw : W.Fixed) (i : Fin n → L) : Cone.Spectral (W.distribution i) :=
  fun v F hc hz => support hw i v F hc (fun p hp => hz p (causal_sub n hp))

/-- Choose generating fields, for instance tensor components with
their Wick phases incorporated in the labels. -/
structure Generators (W : System d L) where
  J : Type
  label : J → L
  span : Submodule.span ℂ (Set.range label) = ⊤
  translation : ∀ x : H4, ∀ j, W.onLabels (d.M.pureTranslation x) (label j) = label j

namespace Generators
variable (G : W.Generators)

include G in
theorem fixed : W.Fixed := by
  intro x i
  have hi : i ∈ Submodule.span ℂ (Set.range G.label) := by rw [G.span]; exact Submodule.mem_top
  refine TensorWightman.span_induction (p := fun z => W.onLabels (d.M.pureTranslation x) z = z) hi ?_ (map_zero _) ?_ ?_
  · rintro _ ⟨j,rfl⟩
    exact G.translation x j
  · intro u v hu hv
    rw [map_add,hu,hv]
  · intro c v hv
    rw [_root_.map_smul,hv]

def values (a : Σ i : Labels G.J, RawTest i.1) := W.distribution (G.label ∘ a.1.2) a.2

def reach := Submodule.span ℂ (Set.range G.values)

def accepts (B : W.Prefix) := ∀ m : ℕ, ∀ (i : Fin m → G.J) (f : Fin m → SpaceTest),
    (B.act (W.letters (G.label ∘ i) f) : E) ∈ G.reach

lemma start : G.accepts W.empty := by
  intro m i f
  obtain ⟨g,hg⟩ := Classical.axiomOfChoice (fun k => onto (f k))
  apply Submodule.subset_span
  refine ⟨⟨⟨m,i⟩,flip m (Lists.elementary g)⟩,?_⟩
  change W.distribution (G.label ∘ i) _ = (W.letters (G.label ∘ i) f : E)
  rw [W.on_products,show smear ∘ g = f from funext hg]

lemma push_label {B : W.Prefix} (h : G.accepts B) (u : L) (g : SpaceTest) :
    G.accepts (B.push u g) := by
  intro m i f
  have hu : u ∈ Submodule.span ℂ (Set.range G.label) := by rw [G.span]; exact Submodule.mem_top
  let y := W.letters (G.label ∘ i) f
  change (B.act (W.field u g y) : E) ∈ G.reach
  refine TensorWightman.span_induction (p := fun z => (B.act (W.field z g y) : E) ∈ G.reach) hu ?_ ?_ ?_ ?_
  · rintro _ ⟨j,rfl⟩
    have ht := h (m+1) (Fin.cons j i) (Fin.cons g f)
    have he : Fin.tail (G.label ∘ Fin.cons j i) = G.label ∘ i := by
      funext k
      simp [Fin.tail]
    rw [W.cons,he,Fin.tail_cons,comp_apply,Fin.cons_zero,Fin.cons_zero] at ht
    exact ht
  · simp
  · intro a b ha hb
    simp only [map_add,LinearMap.add_apply,Submodule.coe_add]
    exact G.reach.add_mem ha hb
  · intro c a ha
    simp only [_root_.map_smul,LinearMap.smul_apply,Submodule.coe_smul_of_tower]
    exact G.reach.smul_mem c ha

lemma contains (l : List (L × SpaceTest)) (B : W.Prefix) (h : G.accepts B) :
    (B.act (word W.field W.Ω l) : E) ∈ G.reach := by
  induction l generalizing B with
  | nil =>
    have ht := h 0 Fin.elim0 Fin.elim0
    simpa only [word,letters,List.ofFn_zero] using! ht
  | cons a l ih =>
    obtain ⟨u,g⟩ := a
    exact ih _ (G.push_label h u g)

theorem cyclic : Dense (G.reach : Set E) := by
  apply W.dense.mono
  rw [W.cyclic]
  apply Submodule.span_le.mpr
  rintro _ ⟨l,rfl⟩
  exact G.contains l W.empty G.start

def family : Cone.Family E where
  I := Labels G.J
  length := fun i => i.1
  fields i := W.distribution (G.label ∘ i.2)
  support i := spectral G.fixed (G.label ∘ i.2)
  cyclic := G.cyclic

theorem patch_total (U : ∀ j : Labels G.J, Patch j.1) (tests : ∀ j, Samples (U j)) :
    Dense (Submodule.span ℂ (Set.range (fun p : Labels G.J × ℕ =>
      Cone.smeared (W.distribution (G.label ∘ p.1.2)) ((tests p.1).test p.2))) : Set E) :=
  @Cone.Family.sample_total E _ _ _ G.family U tests

end Generators

def allOrdered (n : ℕ) : Patch n where
  U := positive n
  isOpen := positive_open n
  inside := Subset.rfl
  nonempty := ⟨fun _ => (1,0),fun _ => zero_lt_one⟩

end TensorWightman.QFT.Wightman.System
end
end

section
open MeasureTheory Set Filter Topology Function
open scoped Real InnerProductSpace
noncomputable section
namespace TensorWightman.QFT.Wightman
open Profile Tube
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E} {W : System d L}
    {n : ℕ}

namespace System
def point (W : System d L) (i : Fin n → L) := Cone.atPoint (W.distribution i)
def average (W : System d L) (i : Fin n → L) := Cone.smeared (W.distribution i)

theorem analytic (W : System d L) (i : Fin n → L) (v : E) :
    AnalyticOnNhd ℝ (fun x => ⟪v,W.point i x⟫_ℂ) (positive n) :=
  Pair.ordered_analytic (Cone.scalar (W.distribution i) v)

theorem holomorphic (W : System d L) (i : Fin n → L) (v : E) :
    AnalyticOnNhd ℂ (fun z => ⟪v,W.distribution i (Residual.packet (Cone.cone n) z)⟫_ℂ)
      (Residual.interior (Cone.cone n)) :=
  Joint.analytic (Cone.scalar (W.distribution i) v)

end System

end TensorWightman.QFT.Wightman
end
end
