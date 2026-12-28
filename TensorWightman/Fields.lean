module

public import TensorWightman.SpectralMeasure
public import TensorWightman.Tests

@[expose] public section

open scoped ContDiff

/-! Spacetime test maps, local field systems and vacuum functionals. -/
section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Lie
open Profile Pairing

abbrev J := Fin 3
def e : Four := (1,0)
def dir (i : J) : Space3 := ![(1,0,0),(0,1,0),(0,0,1)] i
def v (i : J) : Four := (0,dir i)

variable {f : Four → ℝ}

end TensorWightman.QFT.Lie
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Null
open Profile Flux
open Modulation (Test)
open Fields (Index Args)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {s : Spectral E} {I Tag : Type} {r : Tag → ℕ}

def F (s : Spectral E) := s.P.cyclic.some

end TensorWightman.QFT.Null
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Null
open Profile
open Flux (Ix)
open Modulation (Test)
open Fields (Index Args)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {s : Spectral E} {I Tag : Type} {r : Tag → ℕ}
open Lie (dir)
def U (i : Ix) : Four := ![Lie.e,Lie.v 0,Lie.v 1,Lie.v 2] i

lemma mink_U (p : Four) (i : Ix) :
    mink p (U i) = KL.lower p i := by
  fin_cases i <;> simp [U,mink,Lie.v,Lie.e,dir,Pairing.dot,KL.lower]

end TensorWightman.QFT.Null
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Mass
open Profile Lie
open Flux (Ix)

lemma m_comm (u v : Four) : mink u v = mink v u := by rw [mink,mink,mul_comm,dot_swap]

end TensorWightman.QFT.Mass
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Wightman
open Profile
open Last (pos mom Data)
open Corr (SpaceTest)
open Flux (Ix)
open Null (U)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {s : Spectral E} {d : Data E} {L : Type} [AddCommGroup L] [Module ℂ L]

open scoped FourierTransform
open Corr (fromMom freq)
open Source (times)
open Modulation (Test)

lemma component (i : Ix) (y : H4) :
    2 * π * ⟪y,coords (U i)⟫_ℝ = KL.lower (freq.symm y) i := by
  obtain ⟨p,rfl⟩ := freq.surjective y
  rw [freq.symm_apply_apply,real_inner_comm,← Null.mink_U,Mass.m_comm]
  change 2 * π * ⟪coords (U i),Tensor.frequency false (Corr.down p)⟫_ℝ = _
  simp only [Tensor.event_inner,Tensor.event,Bool.false_eq_true,ite_false,
    coords.symm_apply_apply,Corr.down_apply,dot_neg'',mink,sub_eq_add_neg]

def derivative (i : Ix) := LineDeriv.lineDerivOpCLM ℂ (SchwartzMap H4 ℂ) (coords (U i))

theorem momentum_derivative (i : Ix) (f : Test) :
    derivative i (fromMom f) = (-Complex.I) • fromMom (times i f) := by
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ freq.symm f
  let k := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ freq.symm (times i f)
  have hi : Integrable (fun x => ‖x‖ * ‖g x‖) volume := by
    simpa only [pow_one] using! g.integrable_pow_mul volume 1
  have hj : Integrable (VectorFourier.fourierSMulRight (innerSL ℝ) g) volume := by
    refine (hi.const_mul (2 * π * ‖innerSL ℝ (E := H4)‖)).mono' g.integrable.1.fourierSMulRight ?_
    filter_upwards with y
    simp only [← mul_assoc]
    exact VectorFourier.norm_fourierSMulRight_le _ _ _
  have he : (fun y => VectorFourier.fourierSMulRight (innerSL ℝ) g y (coords (U i))) =
      ⇑((-Complex.I) • k) := by
    funext y
    rw [VectorFourier.fourierSMulRight_apply,show (innerSL ℝ y) (coords (U i)) = ⟪y,coords (U i)⟫_ℝ from rfl]
    simp only [Complex.real_smul,
      g,k,smul_apply,smul_eq_mul,SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
      comp_apply,Source.times_apply,← component,Complex.ofReal_mul,Complex.ofReal_ofNat]
    ring
  apply SchwartzMap.ext
  intro x
  change fderiv ℝ (⇑((FourierTransform.fourierCLE ℂ (SchwartzMap H4 ℂ)) g)) x (coords (U i)) =
    ((-Complex.I) • (FourierTransform.fourierCLE ℂ (SchwartzMap H4 ℂ)) k) x
  rw [FourierTransform.fourierCLE_apply,SchwartzMap.fourier_coe,Real.fderiv_fourier g.integrable hi,
    Real.fourier_continuousLinearMap_apply hj,he,← SchwartzMap.fourier_coe,← FourierTransform.fourierCLE_apply (R := ℂ),
    _root_.map_smul]

def ordered : H4 ≃L[ℝ] H4 := pos.symm.trans coords
def adapt : SpaceTest →L[ℂ] SpaceTest :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ ordered
def original : SpaceTest →L[ℂ] SpaceTest :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ ordered.symm

lemma adapt_apply (f : SpaceTest) (x : H4) : adapt f x = f (ordered x) := rfl
lemma original_apply (f : SpaceTest) (x : H4) : original f x = f (ordered.symm x) := rfl
lemma adapt_original (f : SpaceTest) : adapt (original f) = f := by
  ext x
  rw [adapt_apply,original_apply,ordered.symm_apply_apply]
lemma original_adapt (f : SpaceTest) : original (adapt f) = f := by
  ext x
  rw [original_apply,adapt_apply,ordered.apply_symm_apply]

lemma adapt_adj (f : SpaceTest) : adapt (Corr.adj f) = Corr.adj (adapt f) := by
  ext x
  rfl

def partialLast (i : Ix) := LineDeriv.lineDerivOpCLM ℂ (SchwartzMap H4 ℂ) (pos (U i))

def Separate (f g : SpaceTest) :=
  ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, Last.square (x-y) < 0

lemma support_adapt (f : SpaceTest) :
    MapsTo ordered (tsupport (adapt f)) (tsupport f) :=
  (show MapsTo ordered (support (adapt f)) (support f) from fun _ hx => hx).closure ordered.continuous

lemma separate {f g : SpaceTest} (h : Corr.Separated f g) : Separate (adapt f) (adapt g) := by
  intro x hx y hy
  have he := h _ (support_adapt f hx) _ (support_adapt g hy)
  unfold Tensor.Spacelike at he
  rw [← map_sub] at he
  change mink (coords.symm (coords (pos.symm (x-y)))) (coords.symm (coords (pos.symm (x-y)))) < 0 at he
  rwa [coords.symm_apply_apply,← Last.square_pos,pos.apply_symm_apply] at he

def imageOf (d : Data E) (g : d.M.G) (x : H4) :=
  (d.M.coordinates g).1.val.val x + (d.M.coordinates g).2

lemma linear_boost (d : Data E) (b : Space3) :
    (d.M.coordinates (d.M.action.pureBoost b)).1.val.val = Last.into (B b) := by
  have he := d.M.action.linear_boost b
  change Last.out (d.M.coordinates _).1.val.val = B b at he
  rw [← he,Last.into_out]

lemma translate (d : Data E) (q : Four) (x : H4) :
    imageOf d (d.M.pureTranslation (pos q)) x = x + pos q := by
  rw [imageOf,(d.M.translationCoordinates _).1,(d.M.translationCoordinates _).2]
  rfl

lemma boost_image (d : Data E) (b : Space3) (x : H4) :
    imageOf d (d.M.action.pureBoost b) (ordered.symm x) =
      ordered.symm (Corr.eventB b x) := by
  have hz := d.M.action.shift_boost b
  change pos.symm (d.M.coordinates _).2 = 0 at hz
  have he := pos.symm.map_eq_zero_iff.mp hz
  unfold imageOf
  rw [linear_boost,he,add_zero,Last.into_apply]
  change pos (B b (pos.symm (pos (coords.symm x)))) = pos (coords.symm (coords (B b (coords.symm x))))
  rw [pos.symm_apply_apply,coords.symm_apply_apply]

lemma translate_image (d : Data E) (q : Four) (x : H4) :
    imageOf d (d.M.pureTranslation (pos q)) (ordered.symm x) =
      ordered.symm (x + coords q) := by
  rw [translate,map_add]
  change _ = _ + pos (coords.symm (coords q))
  rw [coords.symm_apply_apply]

end TensorWightman.QFT.Wightman
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Wightman
open Profile
open Last (pos mom Data)
open Corr (SpaceTest)
open Flux (Ix)
open Null (U)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {s : Spectral E} {d : Data E} {L : Type} [AddCommGroup L] [Module ℂ L]

open Fields (Index)

/-- Ordered products use the common invariant domain. -/
def word {D : Submodule ℂ E} (F : L →ₗ[ℂ] SpaceTest →ₗ[ℂ] D →ₗ[ℂ] D) (v : D) :
    List (L × SpaceTest) → D
  | [] => v
  | (i,f) :: l => F i f (word F v l)

/-- W1, W2, W3 as needed here. The group and the PVM are supplied by
Last.Data. The covariance of the vacuum is required for all symmetries. -/
structure System (d : Data E) (L : Type) [AddCommGroup L] [Module ℂ L] where
  domain : Submodule ℂ E
  vacuum : d.o.Ω ∈ domain
  field : L →ₗ[ℂ] SpaceTest →ₗ[ℂ] domain →ₗ[ℂ] domain
  adjointLabel : L →ₛₗ[starRingEnd ℂ] L
  dense : Dense (domain : Set E)
  cyclic : domain = Submodule.span ℂ
    (range (fun l => (word field ⟨d.o.Ω,vacuum⟩ l : E)))
  tempered : ∀ i (v : domain), Continuous (fun f => (field i f v : E))
  adjoint : ∀ i f (u v : domain),
    ⟪(field i f u : E),(v : E)⟫_ℂ = ⟪(u : E),(field (adjointLabel i) (Corr.adj f) v : E)⟫_ℂ
  onLabels : d.M.G → L ≃ₗ[ℂ] L
  onTests : d.M.G → SpaceTest → SpaceTest
  pullback : ∀ g f x, onTests g f x =
    f (((d.M.coordinates g).1.val⁻¹).val (x - (d.M.coordinates g).2))
  invariant : ∀ g, MapsTo (d.M.onStates g) (domain : Set E) domain
  fixes : ∀ g, d.M.onStates g d.o.Ω = d.o.Ω
  covariance : ∀ g i f (v : domain),
    d.M.onStates g (field i f v : E) =
      (field (onLabels g i) (onTests g f) ⟨d.M.onStates g v,invariant g v.2⟩ : E)
  locality : ∀ i j f g, Separate f g →
    ∀ v : domain, field i f (field j g v) = field j g (field i f v)

namespace System
variable (W : System d L)
def Ω : W.domain := ⟨d.o.Ω,W.vacuum⟩
def vec (i : L) (f : SpaceTest) := (W.field i f W.Ω : E)

lemma tests (g : d.M.G) (f : SpaceTest) (x : H4) :
    W.onTests g f (imageOf d g x) = f x := by
  rw [W.pullback,imageOf,add_sub_cancel_right]
  have he := congrArg (fun T : Last.Endom => T x) (d.M.coordinates g).1.val.inv_val
  exact congrArg f he
end System

variable {W : System d L}

end TensorWightman.QFT.Wightman
end
end

section
/-! The vacuum functional on simple words. The slot condition is
separate Schwartz continuity and complex multilinearity on field
labels and tests. The positivity test uses finite polynomials. -/
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Reconstruction
open Profile Last Last.Bochner Wightman
open Corr (SpaceTest)

variable {L : Type} [AddCommGroup L] [Module ℂ L]

abbrev Words (L : Type) := List (L × SpaceTest)

def dagger (A : L →ₛₗ[starRingEnd ℂ] L) (l : Words L) : Words L :=
  l.reverse.map (fun a => (A a.1,Corr.adj a.2))

structure Functionals (L : Type) [AddCommGroup L] [Module ℂ L] where
  W : Words L → ℂ
  A : L →ₛₗ[starRingEnd ℂ] L
  involution : Function.Involutive A
  normalized : W [] = 1
  positive : KernelPositive (fun l r => W (dagger A l ++ r))
  slots : ∀ l r : Words L, ∃ F : L →ₗ[ℂ] SpaceTest →L[ℂ] ℂ,
    ∀ i f, W (l ++ (i,f) :: r) = F i f

namespace Functionals
variable (W : Functionals L)

def kernel (l r : Words L) := W.W (dagger W.A l ++ r)

def space : Realization W.kernel := W.positive.realize

def slot (l r : Words L) := (W.slots l r).choose

lemma at_slot (l r : Words L) (i : L) (f : SpaceTest) :
    W.W (l ++ (i,f) :: r) = W.slot l r i f :=
  (W.slots l r).choose_spec i f

lemma tempered (l r : Words L) (i : L) :
    Continuous (fun f => W.W (l ++ (i,f) :: r)) := by
  simp_rw [W.at_slot]
  exact (W.slot l r i).continuous

lemma move (i : L) (f : SpaceTest) (l r : Words L) :
    W.kernel ((i,f)::l) r = W.kernel l ((W.A i,Corr.adj f)::r) := by
  simp [kernel,dagger]

lemma reverse_move (i : L) (f : SpaceTest) (l r : Words L) :
    W.kernel l ((i,f)::r) = W.kernel ((W.A i,Corr.adj f)::l) r := by
  rw [W.move,W.involution,Corr.adj_involutive]

lemma hermitian (l r : Words L) : conj (W.kernel r l) = W.kernel l r := by
  have hp : KernelPositive W.kernel := W.positive
  have he := hp.hermitian (Finsupp.single l 1) (Finsupp.single r 1)
  rwa [form_single,form_single] at he

lemma adjoint (l : Words L) : W.W (dagger W.A l) = conj (W.W l) := by
  simpa [kernel,dagger] using! (W.hermitian l []).symm

def Local : Prop := ∀ (i j : L) (f g : SpaceTest),
  HasCompactSupport ⇑f → HasCompactSupport ⇑g → Separate f g → ∀ l r : Words L,
    W.W (l ++ (i,f) :: (j,g) :: r) = W.W (l ++ (j,g) :: (i,f) :: r)

end Functionals

end TensorWightman.QFT.Reconstruction
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate Uniformity
noncomputable section
namespace TensorWightman.QFT.Schwartz
open SchwartzIntegral
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
abbrev S (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] := SchwartzMap P ℂ

theorem countable_uniformity : (𝓤 (S P)).IsCountablyGenerated := by
  rw [uniformity_eq_comap_nhds_zero]
  infer_instance

variable {u : ℕ → S P} (h : CauchySeq u)
include h

lemma control (k j : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ N, ∀ m ≥ N, ∀ n ≥ N, sn k j (u m - u n) < ε := by
  have hs : {v : S P | sn k j v < ε} ∈ 𝓝 0 :=
    (sn_cont _ _).continuousAt.preimage_mem_nhds (gt_mem_nhds (by simpa using! he))
  have hp : {v : (S P × S P) | sn k j (v.2 - v.1) < ε} ∈ 𝓤 (S P) := by
    rw [uniformity_eq_comap_nhds_zero]
    exact preimage_mem_comap hs
  obtain ⟨N,hN⟩ := cauchySeq_iff.mp h _ hp
  exact ⟨N,fun m hm n hn => hN n hn m hm⟩

lemma jets_exist (j : ℕ) (x : P) :
    ∃ z, Tendsto (fun n => jet j x (u n)) atTop (𝓝 z) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε he
  obtain ⟨N,hN⟩ := control h 0 j he
  refine ⟨N,fun m hm n hn => ?_⟩
  rw [dist_eq_norm,← map_sub]
  exact (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ _ _ _).trans_lt (hN m hm n hn)

def limJet (j : ℕ) (x : P) := (jets_exist h j x).choose

lemma lim_spec (j : ℕ) (x : P) :
    Tendsto (fun n => jet j x (u n)) atTop (𝓝 (limJet h j x)) := (jets_exist h j x).choose_spec

lemma error (k j : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ N, ∀ m ≥ N, ∀ x : P, ‖x‖ ^ k * ‖jet j x (u m) - limJet h j x‖ ≤ ε := by
  obtain ⟨N,hN⟩ := control h k j he
  refine ⟨N,fun m hm x => ?_⟩
  apply le_of_tendsto (tendsto_const_nhds.mul (tendsto_const_nhds.sub (lim_spec h j x)).norm)
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [← map_sub]
  exact (SchwartzMap.le_seminorm ℂ k j _ _).trans (hN m hm n hn).le

def nextJet (j : ℕ) (x : P) :=
  continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => P) ℂ (limJet h (j+1) x)

lemma uniform (j : ℕ) :
    TendstoUniformly (fun n => fderiv ℝ (iteratedFDeriv ℝ j (u n))) (nextJet h j) atTop := by
  refine (Metric.tendstoUniformly_iff (f := nextJet h j) (F := fun n => fderiv ℝ (iteratedFDeriv ℝ j (u n)))).mpr ?_
  intro ε he
  obtain ⟨N,hN⟩ := error h 0 (j+1) (half_pos he)
  filter_upwards [eventually_ge_atTop N] with n hn x
  rw [fderiv_iteratedFDeriv,comp_apply,nextJet,dist_comm]
  let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => P) ℂ
  refine lt_of_eq_of_lt (e.isometry.dist_eq (iteratedFDeriv ℝ (j+1) (u n) x) (limJet h (j+1) x)) ?_
  rw [dist_eq_norm]
  simpa only [pow_zero,one_mul] using! (hN n hn x).trans_lt (half_lt_self he)

lemma diff (j : ℕ) (x : P) : HasFDerivAt (limJet h j) (nextJet h j x) x :=
  hasFDerivAt_of_tendstoUniformly (uniform h j)
    (fun n y => ((u n).smooth'.differentiable_iteratedFDeriv (m := j) (mod_cast ENat.natCast_lt_top j) y).hasFDerivAt)
    (lim_spec h j) x

def limit (x : P) := continuousMultilinearCurryFin0 ℝ P ℂ (limJet h 0 x)

lemma limit_jets (j : ℕ) : iteratedFDeriv ℝ j (limit h) = limJet h j := by
  induction j with
  | zero =>
    funext x
    rw [iteratedFDeriv_zero_eq_comp,comp_apply,limit,LinearIsometryEquiv.symm_apply_apply]
  | succ n ih =>
    funext x
    rw [iteratedFDeriv_succ_eq_comp_left,comp_apply,ih,(diff h n x).fderiv,nextJet,
      LinearIsometryEquiv.symm_apply_apply]

lemma smooth : ContDiff ℝ ∞ (limit h) := by
  rw [contDiff_iff_continuous_differentiable]
  have hv (j : ℕ) : Differentiable ℝ (iteratedFDeriv ℝ j (limit h)) := by
    rw [limit_jets]
    exact fun x => (diff h j x).differentiableAt
  exact ⟨fun m _ => (hv m).continuous,fun m _ => hv m⟩

def target : S P where
  toFun := limit h
  smooth' := smooth h
  decay' k j := by
    obtain ⟨N,hN⟩ := error h k j zero_lt_one
    refine ⟨sn k j (u N) + 1,fun x => ?_⟩
    rw [limit_jets]
    have h₁ := norm_le_norm_add_norm_sub (jet j x (u N)) (limJet h j x)
    apply (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ ‖x‖ ^ k)).trans
    rw [mul_add]
    exact add_le_add (SchwartzMap.le_seminorm ℂ _ _ _ _) (hN N le_rfl x)

theorem converge : Tendsto u atTop (𝓝 (target h)) := by
  apply ((schwartz_withSeminorms ℂ P ℂ).tendsto_nhds _ _).mpr
  rintro ⟨k,j⟩ ε he
  obtain ⟨N,hN⟩ := error h k j (half_pos he)
  filter_upwards [eventually_ge_atTop N] with n hn
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℂ k j _ (half_pos he).le ?_) (half_lt_self he)
  intro x
  change ‖x‖ ^ k * ‖jet j x (u n - target h)‖ ≤ _
  rw [map_sub]
  change ‖x‖ ^ k * ‖jet j x (u n) - iteratedFDeriv ℝ j (limit h) x‖ ≤ _
  rw [limit_jets]
  exact hN n hn x

omit h in
theorem complete : CompleteSpace (S P) := by
  let : (𝓤 (S P)).IsCountablyGenerated := countable_uniformity
  exact UniformSpace.complete_of_cauchySeq_tendsto (fun _ hc => ⟨target hc,converge hc⟩)

omit h in
theorem baire : BaireSpace (S P) := by
  let : (𝓤 (S P)).IsCountablyGenerated := countable_uniformity
  let : CompleteSpace (S P) := complete
  infer_instance

end TensorWightman.QFT.Schwartz
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Wightman
open Profile
open Last (pos mom Data)
open Corr (SpaceTest)
open Flux (Ix)
open Null (U)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {s : Spectral E} {d : Data E} {L : Type} [AddCommGroup L] [Module ℂ L]

variable {W : System d L}

def Generates (d : Data E) (H : E →ₗ.[ℂ] E) :=
  ∀ u v, (u,v) ∈ H.graph ↔
    HasDerivAt (fun r : ℝ => d.M.onStates (d.M.pureTranslation (pos (r,0))) u) (Complex.I • v) 0

end TensorWightman.QFT.Wightman
end
end
