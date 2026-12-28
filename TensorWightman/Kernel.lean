module

public import TensorWightman.TensorProduct

@[expose] public section

/-! Extension to joint Schwartz tests, ordered products and suffix sums. -/
section
/-! The Schwartz kernel theorem for a continuous bilinear map
with one arbitrary four-dimensional factor and Banach target. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Tests
open Schwartz (S)
open SchwartzIntegral Profile
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
open Modulation Growth
open Corr (forward fromMom SpaceTest)
open Profile

lemma tensorBound_cont (k j : ℕ) : Continuous (fun p : S X × S Y => tensorBound p.1 p.2 k j) := by
  unfold tensorBound
  refine continuous_finsetSum _ fun i _ => ?_
  exact continuous_const.mul ((((sn_cont _ _).comp continuous_fst).mul
    ((sn_cont _ _).comp continuous_snd)).add (((sn_cont _ _).comp continuous_fst).mul
      ((sn_cont _ _).comp continuous_snd)))

lemma tensor_sn (f : S X) (g : S Y) (k j : ℕ) :
    sn k j (tensor f g) ≤ tensorBound f g k j := by
  exact SchwartzMap.seminorm_le_bound ℂ k j (tensor f g)
    (by apply le_trans _ (tensor_jet f g k j 0); positivity) (tensor_jet f g k j)

theorem tensor_cont : Continuous (fun q : S X × S Y => tensor q.1 q.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply ((schwartz_withSeminorms ℂ (X × Y) ℂ).tendsto_nhds _ _).mpr
  rintro ⟨k,j⟩ ε hε
  have h₁ : Continuous (fun q : S X × S Y => (q.1 - p.1, q.2)) := by fun_prop
  have h₂ : Continuous (fun q : S X × S Y => (p.1, q.2 - p.2)) := by fun_prop
  have h := (((tensorBound_cont k j).comp h₁).add ((tensorBound_cont k j).comp h₂)).tendsto p
  have hz : tensorBound (p.1 - p.1) p.2 k j + tensorBound p.1 (p.2-p.2) k j = 0 := by
    simp [tensorBound]
  simp only [Pi.add_apply,comp_apply,hz] at h
  filter_upwards [h.eventually (gt_mem_nhds hε)] with q hq
  have he : tensor q.1 q.2 - tensor p.1 p.2 = tensor (q.1-p.1) q.2 + tensor p.1 (q.2-p.2) := by
    apply SchwartzMap.ext
    intro x
    simp only [add_apply,sub_apply,tensor_apply]
    ring
  change sn k j (tensor q.1 q.2 - tensor p.1 p.2) < ε
  rw [he]
  exact ((map_add_le_add _ _ _).trans (add_le_add (tensor_sn _ _ _ _) (tensor_sn _ _ _ _))).trans_lt hq

def tensorLeft (g : S Y) : S X →L[ℂ] S (X × Y) where
  toFun f := tensor f g
  map_add' f f' := SchwartzMap.ext (by intro p; simp [add_mul])
  map_smul' c f := SchwartzMap.ext (by intro p; simp [mul_assoc])
  cont := tensor_cont.comp (continuous_id.prodMk continuous_const)

def tensorRight (f : S X) : S Y →L[ℂ] S (X × Y) where
  toFun g := tensor f g
  map_add' g g' := SchwartzMap.ext (by intro p; simp [mul_add])
  map_smul' c g := SchwartzMap.ext (by intro p; simp [mul_left_comm])
  cont := tensor_cont.comp (continuous_const.prodMk continuous_id)

namespace Pairing
variable [NormedSpace ℝ E]
theorem extend_tensor (B : Pairing Four Y E) (f : SpaceTest) (g : S Y) :
    B.extend (tensor f g) = B.A (forward f) g := by
  let u := forward f
  let G (r : ℝ) := u - Carriers.tail u r
  have ht : Tendsto G atTop (𝓝 u) := by
    simpa using! (tendsto_const_nhds (x := u)).sub (Carriers.tail_small u)
  have h : Tendsto (fun r => fromMom (G r)) atTop (𝓝 f) := by
    have h' := (fromMom.continuous.tendsto u).comp ht
    rw [show fromMom u = f from Corr.right f] at h'
    exact h'
  refine tendsto_nhds_unique ((B.extend.continuous.comp (tensorLeft g).continuous).continuousAt.tendsto.comp h) ?_
  apply ((B.first g).continuousAt.tendsto.comp ht).congr
  intro r
  have hc : HasCompactSupport ⇑(forward (fromMom (G r))) := by
    rw [Corr.left]
    exact Carriers.compact _ _
  exact ((B.extend_compact (fromMom (G r)) g hc).trans (by rw [Corr.left]; rfl)).symm

def pre (B : Pairing H4 Y E) : Pairing Four Y E where
  A := B.A.comp fromMom.toLinearMap
  first := fun g => (B.first g).comp fromMom.continuous

def kernel (B : Pairing H4 Y E) : Joint Y →L[ℂ] E := B.pre.extend

theorem kernel_tensor (B : Pairing H4 Y E) (f : SpaceTest) (g : S Y) :
    B.kernel (tensor f g) = B.A f g := by
  rw [kernel,extend_tensor]
  change B.A (fromMom (forward f)) g = _
  rw [Corr.right]

def inCoordinates (B : Pairing X Y E) (e : X ≃L[ℝ] H4) : Pairing H4 Y E where
  A := B.A.comp (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e).toLinearMap
  first := fun g => (B.first g).comp (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e).continuous

def jointMap (B : Pairing X Y E) (e : X ≃L[ℝ] H4) : S (X × Y) →L[ℂ] E :=
  (B.inCoordinates e).kernel.comp (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (e.symm.prodCongr (ContinuousLinearEquiv.refl ℝ Y)))

theorem jointMap_tensor (B : Pairing X Y E) (e : X ≃L[ℝ] H4) (f : S X) (g : S Y) :
    B.jointMap e (tensor f g) = B.A f g := by
  let h := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm f
  have hh : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e h = f := by
    apply SchwartzMap.ext
    intro x
    change f (e.symm (e x)) = _
    rw [e.symm_apply_apply]
  have hs : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (e.symm.prodCongr (ContinuousLinearEquiv.refl ℝ Y)) (tensor f g) = tensor h g :=
    SchwartzMap.ext fun _ => rfl
  rw [jointMap,ContinuousLinearMap.comp_apply,hs,kernel_tensor]
  change B.A (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e h) g = _
  rw [hh]

end Pairing
end TensorWightman.QFT.Tests
end
end

section
/-! Uniqueness of the joint distribution by Fourier inversion on
compactly supported tests and removal of the tail. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Tests
open Schwartz (S)
open SchwartzIntegral Profile
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
open Modulation Growth
open Corr (forward fromMom SpaceTest)
open Profile

open Residual (waves waves_re)

lemma phase_test (L : Residual.Form X) (hl : ∀ p, (L p).re = 0) (f : S X) :
    ∃ g : S X, ∀ p, g p = Complex.exp (L p) * f p := by
  let K := ContinuousLinearMap.toSpanSingleton ℝ L
  have hk : Pure K := by
    intro r p
    change (r • L p).re = 0
    simp [Complex.real_smul,hl]
  refine ⟨shift (K := K) hk f 1,fun p => ?_⟩
  change Complex.exp ((1:ℝ) • L p) * f p = _
  rw [one_smul]

lemma phase_tensor (L : Residual.Form (X × Y)) (hl : ∀ p, (L p).re = 0) (f : S X) (g : S Y) :
    ∃ f' : S X, ∃ g' : S Y, ∀ p, tensor f' g' p = Complex.exp (L p) * tensor f g p := by
  obtain ⟨f',hf⟩ := phase_test (L.comp (ContinuousLinearMap.inl ℝ X Y)) (fun x => hl (x,0)) f
  obtain ⟨g',hg⟩ := phase_test (L.comp (ContinuousLinearMap.inr ℝ X Y)) (fun y => hl (0,y)) g
  refine ⟨f',g',fun p => ?_⟩
  have he : L p = L (p.1,0) + L (0,p.2) := by rw [← map_add]; simp
  rw [tensor_apply,hf,hg,tensor_apply,he,Complex.exp_add]
  change Complex.exp (L (p.1,0)) * f p.1 * (Complex.exp (L (0,p.2)) * g p.2) = _
  ring

theorem dense_of_zero {D : Set (S X)}
    (hz : ∀ W : S X →L[ℂ] ℂ, (∀ f ∈ D, W f = 0) → W = 0) :
    Dense (Submodule.span ℂ D : Set (S X)) := by
  intro x
  by_contra hn
  let M := Submodule.span ℂ D
  have hc : Convex ℝ (closure (M : Set (S X))) := (M.restrictScalars ℝ).convex.closure
  obtain ⟨W,u,h,hx⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ) hc isClosed_closure hn
  have h0 := h 0 (subset_closure M.zero_mem)
  have he : W = 0 := by
    apply hz
    intro f hf
    by_contra hw
    have hy := h (((u:ℂ)/W f) • f)
      (subset_closure (M.smul_mem _ (Submodule.subset_span hf)))
    rw [_root_.map_smul,smul_eq_mul,div_mul_cancel₀ _ hw] at hy
    exact (lt_irrefl u) hy
  rw [he] at hx
  rw [map_zero] at h0
  exact (lt_irrefl _) (hx.trans h0)

variable [FiniteDimensional ℝ X] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H]

lemma expand_test (e : X ≃L[ℝ] H) (φ f : S X) :
    (summable (K := waves e) (waves_re e)
      (FourierTransform.fourierCLE ℂ (SchwartzMap _ ℂ) (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm f))
      φ volume).test = product f φ := by
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm f
  let F := FourierTransform.fourierCLE ℂ (SchwartzMap _ ℂ) g
  apply SchwartzMap.ext
  intro p
  have hi : f p = (FourierTransform.fourierCLE ℂ (SchwartzMap _ ℂ)).symm F (e p) := by
    rw [show F = _ from (rfl : F = (FourierTransform.fourierCLE ℂ (SchwartzMap _ ℂ)) g),
      ContinuousLinearEquiv.symm_apply_apply]
    change _ = f (e.symm (e p))
    rw [e.symm_apply_apply]
  change (∫ v : H, (F v • shift (K := waves e) (waves_re e) φ v) p) = f p * φ p
  rw [hi,FourierTransform.fourierCLE_symm_apply,SchwartzMap.fourierInv_coe,Real.fourierInv_eq',
    ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with v
  rw [smul_apply,smul_eq_mul,smul_eq_mul]
  change F v * (Complex.exp (waves e v p) * φ p) = _
  rw [Residual.waves_apply]
  ring

variable [FiniteDimensional ℝ Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y]

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] in
lemma compact_zero (W : S (X × Y) →L[ℂ] ℂ) (h : ∀ f g, W (tensor f g) = 0)
    (F : S (X × Y)) (hc : HasCompactSupport ⇑F) : W F = 0 := by
  let Q := EuclideanSpace ℝ (Fin (Module.finrank ℝ (X × Y)))
  obtain ⟨e⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
    (show Module.finrank ℝ (X × Y) = Module.finrank ℝ Q by simp [Q])
  obtain ⟨r,_,hr⟩ := (show IsCompact (tsupport ⇑F) from hc).isBounded.subset_closedBall_lt 0 0
  obtain ⟨f,hf⟩ := Growth.exists_cut (Y := X) r
  obtain ⟨g,hg⟩ := Growth.exists_cut (Y := Y) r
  have hh : product F (tensor f g) = F := by
    apply SchwartzMap.ext
    intro p
    rw [product_apply,tensor_apply]
    by_cases hp : F p = 0
    · rw [hp,zero_mul]
    have ht := hr (subset_tsupport _ hp)
    rw [Metric.mem_closedBall,dist_zero_right] at ht
    rw [hf _ ((norm_fst_le p).trans ht),hg _ ((norm_snd_le p).trans ht),one_mul,mul_one]
  rw [← hh,← expand_test e,interchange]
  apply integral_eq_zero_of_ae
  filter_upwards with v
  obtain ⟨a,b,ht⟩ := phase_tensor _ (waves_re e v) f g
  have he : shift (K := waves e) (waves_re e) (tensor f g) v = tensor a b :=
    SchwartzMap.ext fun p => (ht p).symm
  rw [_root_.map_smul,he,h,smul_zero]
  rfl

theorem tensor_zero (W : S (X × Y) →L[ℂ] ℂ)
    (h : ∀ f g, W (tensor f g) = 0) : W = 0 := by
  ext F
  have ht : Tendsto (fun r => F - Carriers.tail F r) atTop (𝓝 F) := by
    simpa using! (tendsto_const_nhds (x := F)).sub (Carriers.tail_small F)
  refine tendsto_nhds_unique ((W.continuous.tendsto F).comp ht) ?_
  exact tendsto_const_nhds.congr fun r => (compact_zero W h _ (Carriers.compact F r)).symm

theorem tensor_dense :
    Dense (Submodule.span ℂ {F : S (X × Y) | ∃ f g, F = tensor f g} : Set (S (X × Y))) :=
  dense_of_zero fun W h => tensor_zero W fun f g => h _ ⟨f,g,rfl⟩

omit [CompleteSpace E] in
theorem tensor_ext {A B : S (X × Y) →L[ℂ] E}
    (he : ∀ f g, A (tensor f g) = B (tensor f g)) : A = B := by
  apply ContinuousLinearMap.ext_on tensor_dense
  rintro _ ⟨f,g,rfl⟩
  exact he f g

end TensorWightman.QFT.Tests
end
end

section
/-! Elementary Fourier tests on a finite list and their density. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Lists
open Schwartz (S)
open SchwartzIntegral Profile Tests Tube
open Modulation (Test)
variable {n : ℕ}

def splitL (n : ℕ) : Points (n+1) ≃ₗ[ℝ] Four × Points n where
  toFun x := (x 0,Fin.tail x)
  invFun u := Fin.cons u.1 u.2
  left_inv := Fin.cons_self_tail
  right_inv p := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def split (n : ℕ) := (splitL n).toContinuousLinearEquiv

def peel (n : ℕ) : RawTest (n+1) →L[ℂ] S (Four × Points n) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (split n).symm
def pack (n : ℕ) : S (Four × Points n) →L[ℂ] RawTest (n+1) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (split n)

theorem pack_peel (F : RawTest (n+1)) : pack n (peel n F) = F := by
  apply SchwartzMap.ext
  intro p
  exact congrArg F ((split n).symm_apply_apply p)

theorem peel_pack (F : S (Four × Points n)) : peel n (pack n F) = F := by
  apply SchwartzMap.ext
  intro p
  exact congrArg F ((split n).apply_symm_apply p)

def one : RawTest 0 := testOfCompact (fun _ => (1:ℂ)) contDiff_const
  (HasCompactSupport.of_compactSpace _)

def simple : {n : ℕ} → (Fin n → Test) → RawTest n
  | 0, _ => one
  | n+1,f => pack n (tensor (f 0) (simple (Fin.tail f)))

lemma simple_eval (f : Fin n → Test) (p : Points n) :
    simple f p = ∏ i, f i (p i) := by
  induction n with
  | zero =>
    rw [Finset.prod_of_isEmpty]
    rfl
  | succ n ih =>
    rw [simple,Fin.prod_univ_succ]
    change f 0 (p 0) * simple (Fin.tail f) (Fin.tail p) = _
    rw [ih]
    rfl

lemma simple_cons (f : Test) (g : Fin n → Test) :
    simple (Fin.cons f g) = pack n (tensor f (simple g)) := by
  rw [simple,Fin.cons_zero,Fin.tail_cons]

lemma empty_eval (F : RawTest 0) (g : Fin 0 → Test) : F = F 0 • simple g := by
  apply SchwartzMap.ext
  intro p
  rw [smul_apply,smul_eq_mul,simple_eval,Finset.prod_of_isEmpty,mul_one]
  exact congrArg F (Subsingleton.elim _ _)

theorem simple_zero (W : RawTest n →L[ℂ] ℂ)
    (h : ∀ f : Fin n → Test, W (simple f) = 0) : W = 0 := by
  induction n with
  | zero =>
    ext F
    rw [empty_eval F (fun _ => 0),_root_.map_smul,h,smul_zero]
    rfl
  | succ n ih =>
    have hz : W.comp (pack n) = 0 := by
      apply tensor_zero
      intro f g
      have ht : (W.comp (pack n)).comp (tensorRight f) = 0 := by
        apply ih
        intro a
        have hh := h (Fin.cons f a)
        rw [simple_cons] at hh
        exact hh
      exact congrArg (fun T : RawTest n →L[ℂ] ℂ => T g) ht
    ext F
    rw [← pack_peel F]
    exact congrArg (fun T : S (Four × Points n) →L[ℂ] ℂ => T (peel n F)) hz

theorem dense (n : ℕ) : Dense (Submodule.span ℂ (Set.range (@simple n)) : Set (RawTest n)) :=
  dense_of_zero fun W h => simple_zero W fun f => h _ (mem_range_self f)

theorem ext {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A B : RawTest n →L[ℂ] E}
    (he : ∀ f : Fin n → Test, A (simple f) = B (simple f)) : A = B := by
  apply ContinuousLinearMap.ext_on (dense n)
  rintro _ ⟨f,rfl⟩
  exact he f

def origin (n : ℕ) : RawTest n →L[ℂ] ℂ where
  toFun F := F 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    apply continuous_iff_continuousAt.mpr
    intro F
    rw [ContinuousAt,Metric.tendsto_nhds]
    intro ε hε
    have h := (schwartz_withSeminorms ℂ (Points n) ℂ).tendsto_nhds _ _ |>.mp
      (tendsto_id (x := 𝓝 F)) (0,0) ε hε
    filter_upwards [h] with G hG
    rw [dist_eq_norm]
    have hh := SchwartzMap.le_seminorm ℂ 0 0 (G-F) 0
    rw [norm_iteratedFDeriv_zero,pow_zero,one_mul] at hh
    exact hh.trans_lt hG

end TensorWightman.QFT.Lists
end
end

section
/-! The Hilbert-valued distribution of an ordered word. All arguments
are Fourier variables dual to the individual field positions.
The construction carries arbitrary finite prefixes throughout. -/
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

def smear : Test →L[ℂ] SpaceTest := adapt.comp fromMom
lemma onto (x : SpaceTest) : ∃ f : Test, smear f = x :=
  ⟨forward (original x),by rw [smear,ContinuousLinearMap.comp_apply,Corr.right,adapt_original]⟩

lemma adj_continuous : Continuous Corr.adj := by
  apply continuous_iff_continuousAt.mpr
  intro f
  apply ((schwartz_withSeminorms ℂ H4 ℂ).tendsto_nhds _ _).mpr
  rintro ⟨k,j⟩ ε hε
  have ht := (schwartz_withSeminorms ℂ H4 ℂ).tendsto_nhds _ _ |>.mp
    (tendsto_id (x := 𝓝 f)) (k,j) ε hε
  filter_upwards [ht] with g hg
  have he : Corr.adj g - Corr.adj f = Corr.adj (g-f) :=
    SchwartzMap.ext fun p => (map_sub (starRingEnd ℂ) (g p) (f p)).symm
  change sn k j (Corr.adj g - Corr.adj f) < ε
  rw [he]
  refine lt_of_le_of_lt ?_ hg
  apply SchwartzMap.seminorm_le_bound ℂ _ _ _ (apply_nonneg _ _)
  intro x
  change ‖x‖^k * ‖iteratedFDeriv ℝ j (Complex.conjLIE ∘ ⇑(g-f : SpaceTest)) x‖ ≤ _
  rw [Complex.conjLIE.norm_iteratedFDeriv_comp_left]
  exact SchwartzMap.le_seminorm ℂ k j (g-f) x

structure WordMap (W : System d L) (i : Fin n → L) where
  map : W.Prefix → Cone.Distribution E n
  separated : ∀ (B : W.Prefix) (f : Fin n → Test),
    map B (Lists.simple f) = (B.act (W.letters i (smear ∘ f)) : E)

namespace WordMap
variable {i : Fin n → L} (D : W.WordMap i)

theorem adjoint (B : W.Prefix) (v : W.domain) (F : RawTest n) :
    ⟪(v : E),D.map B F⟫_ℂ = ⟪(B.star v : E),D.map W.empty F⟫_ℂ := by
  have he : (innerSL ℂ (v : E)).comp (D.map B) =
      (innerSL ℂ (B.star v : E)).comp (D.map W.empty) := by
    apply Lists.ext
    intro f
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,D.separated,D.separated]
    exact B.pair' v _
  exact congrArg (fun T : RawTest n →L[ℂ] ℂ => T F) he

def attach (B : W.Prefix) (j : L) : Test →ₗ[ℂ] RawTest n →L[ℂ] E where
  toFun f := D.map (B.push j (smear f))
  map_add' f g := by
    apply Lists.ext
    intro h
    rw [add_apply,D.separated,D.separated,D.separated]
    exact map_add ((B.linear j (W.letters i (smear ∘ h))).comp smear.toLinearMap) f g
  map_smul' c f := by
    apply Lists.ext
    intro h
    rw [RingHom.id_apply,smul_apply,D.separated,D.separated]
    exact _root_.map_smul ((B.linear j (W.letters i (smear ∘ h))).comp smear.toLinearMap) c f

def pairing (B : W.Prefix) (j : L) : Tests.Pairing Four (Points n) E where
  A := D.attach B j
  first F := by
    let A : Test →ₗ[ℂ] E :=
      { toFun := fun f => D.attach B j f F
        map_add' := by intro f g; simp
        map_smul' := by intro c f; simp }
    apply Products.strong W.dense A
    intro v
    have he : (fun f => ⟪(v:E),A f⟫_ℂ) = (fun f => ⟪(W.field (W.adjointLabel j)
        (Corr.adj (smear f)) (B.star v) : E),D.map W.empty F⟫_ℂ) :=
      funext fun f => D.adjoint (B.push j (smear f)) v F
    rw [he]
    exact ((W.tempered _ _).comp (adj_continuous.comp smear.continuous)).inner continuous_const

def nil (W : System d L) (i : Fin 0 → L) : W.WordMap i where
  map B := (Lists.origin 0).smulRight (B.act W.Ω : E)
  separated B f := by
    change Lists.simple f 0 • (B.act W.Ω : E) = _
    rw [Lists.simple_eval,Finset.prod_of_isEmpty,one_smul]
    simp only [letters,List.ofFn_zero,word]

def step {j : Fin (n+1) → L} (D : W.WordMap (Fin.tail j)) : W.WordMap j where
  map B := ((D.pairing B (j 0)).jointMap coords).comp (Lists.peel n)
  separated B f := by
    rw [ContinuousLinearMap.comp_apply,Lists.simple,Lists.peel_pack,
      Tests.Pairing.jointMap_tensor]
    change D.map (B.push (j 0) (smear (f 0))) (Lists.simple (Fin.tail f)) = _
    rw [D.separated,W.cons]
    rfl

end WordMap

def wordMap (W : System d L) : {n : ℕ} → (i : Fin n → L) → W.WordMap i
  | 0, i => WordMap.nil W i
  | _+1,i => WordMap.step (W.wordMap (Fin.tail i))

def positions (W : System d L) (i : Fin n → L) := (W.wordMap i).map W.empty

theorem product (W : System d L) (i : Fin n → L) (f : Fin n → Test) :
    W.positions i (Lists.simple f) = (W.letters i (smear ∘ f) : E) :=
  (W.wordMap i).separated _ _

end TensorWightman.QFT.Wightman.System
end
end

section
/-! The change from momenta conjugate to the positions to momenta
conjugate to gaps. A translation in one gap acts on a whole suffix. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Lists
open Schwartz (S)
open SchwartzIntegral Profile Tests Tube
open Modulation (Test)
variable {n : ℕ}

def sums : {n : ℕ} → Points n → Points n
  | 0, _ => 0
  | _+1, x => Fin.cons (∑ k, x k) (sums (Fin.tail x))

lemma sums_zero (x : Points (n+1)) : sums x 0 = ∑ k, x k := by rw [sums,Fin.cons_zero]
lemma sums_succ (x : Points (n+1)) (i : Fin n) :
    sums x i.succ = sums (Fin.tail x) i := by rw [sums,Fin.cons_succ]

lemma sums_inj : Injective (@sums n) := by
  induction n with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ n ih =>
    intro x y h
    have ht : Fin.tail x = Fin.tail y := by
      apply ih
      funext k
      rw [← sums_succ,← sums_succ,h]
    have hs := congrFun h 0
    rw [sums_zero,sums_zero,Fin.sum_univ_succ,Fin.sum_univ_succ] at hs
    change x 0 + ∑ i, Fin.tail x i = y 0 + ∑ i, Fin.tail y i at hs
    rw [ht,add_left_inj] at hs
    exact (Fin.cons_self_tail x).symm.trans (by rw [ht,hs,Fin.cons_self_tail])

def linear (n : ℕ) : Points n →ₗ[ℝ] Points n where
  toFun := sums
  map_add' x y := by
    induction n with
    | zero => exact Subsingleton.elim _ _
    | succ n ih =>
      funext k
      refine Fin.cases ?_ (fun j => ?_) k
      · simp [sums_zero,Finset.sum_add_distrib]
      · rw [Pi.add_apply,sums_succ,sums_succ,sums_succ]
        exact congrFun (ih (Fin.tail x) (Fin.tail y)) j
  map_smul' r x := by
    change sums (r • x) = r • sums x
    induction n with
    | zero => exact Subsingleton.elim _ _
    | succ n ih =>
      funext k
      refine Fin.cases ?_ (fun j => ?_) k
      · simp [sums_zero,Finset.smul_sum]
      · rw [Pi.smul_apply,sums_succ,sums_succ]
        exact congrFun (ih (Fin.tail x)) j

def gaps (n : ℕ) : Points n ≃L[ℝ] Points n :=
  (LinearEquiv.ofBijective (linear n)
    ⟨sums_inj,LinearMap.injective_iff_surjective.mp sums_inj⟩).toContinuousLinearEquiv

def pull (n : ℕ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (F := ℂ) (gaps n)
def push (n : ℕ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (F := ℂ) (gaps n).symm
lemma pull_push (F : RawTest n) : pull n (push n F) = F :=
  SchwartzMap.ext fun q => congrArg F ((gaps n).symm_apply_apply q)
lemma push_pull (F : RawTest n) : push n (pull n F) = F :=
  SchwartzMap.ext fun q => congrArg F ((gaps n).apply_symm_apply q)

def elementary (f : Fin n → Test) := push n (simple f)

theorem elem_dense (n : ℕ) :
    Dense (Submodule.span ℂ (Set.range (@elementary n)) : Set (RawTest n)) := by
  apply dense_of_zero
  intro W h
  have hz : W.comp (push n) = 0 := simple_zero _ (fun f => h (elementary f) (mem_range_self f))
  ext F
  rw [← push_pull F]
  exact congrArg (fun T : RawTest n →L[ℂ] ℂ => T (pull n F)) hz

end TensorWightman.QFT.Lists

namespace TensorWightman.QFT.Wightman.System
open Corr (SpaceTest)
open Profile Tube Lists
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} (W : System d L) {n : ℕ}

def momentum (i : Fin n → L) : Cone.Distribution E n :=
  (W.positions i).comp (Lists.pull n)

lemma on_elements (i : Fin n → L) (f : Fin n → Modulation.Test) :
    W.momentum i (elementary f) = (W.letters i (smear ∘ f) : E) := by
  rw [momentum,elementary,ContinuousLinearMap.comp_apply,pull_push,product]

abbrev Labels (L : Type) := Σ n : ℕ, Fin n → L
def cyclicValue (a : Σ i : Labels L, RawTest i.1) := W.momentum a.1.2 a.2

lemma covers (l : List (L × SpaceTest)) :
    (word W.field W.Ω l : E) ∈ Set.range W.cyclicValue := by
  let i := fun k => (l.get k).1
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice (fun k => onto (l.get k).2)
  refine ⟨⟨⟨l.length,i⟩,elementary f⟩,?_⟩
  change W.momentum i (elementary f) = _
  have he : (fun k => (i k, (smear ∘ f) k)) = l.get := by
    funext k
    simp [i,hf]
  rw [W.on_elements,letters,he,List.ofFn_get]

theorem total : Dense (Submodule.span ℂ (Set.range W.cyclicValue) : Set E) := by
  apply W.dense.mono
  rw [W.cyclic]
  apply Submodule.span_mono
  rintro _ ⟨l,rfl⟩
  exact W.covers l

end TensorWightman.QFT.Wightman.System
end
end
