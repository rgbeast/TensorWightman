module

public import TensorWightman.Poincare

@[expose] public section

/-! Field operators, covariance and spectral conditions on words. -/
section
/-! Wightman fields as operators on a common dense polynomial domain.
The adjoint prescription proves well-definedness even in the
presence of linear relations and of zero-norm words. -/
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Reconstruction
open Profile Last Last.Bochner Wightman
open Corr (SpaceTest)

variable {L : Type} [AddCommGroup L] [Module ℂ L]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {W : Functionals L} (V : Cyclic W.kernel E)

namespace Cyclic

def insert (i : L) (f : SpaceTest) : V.domain →ₗ[ℂ] V.domain :=
  V.operator (List.cons (i,f)) (List.cons (W.A i,Corr.adj f)) (W.reverse_move i f)

lemma insert_element (i : L) (f : SpaceTest) (l : Words L) :
    V.insert i f (V.element l) = V.element ((i,f)::l) :=
  V.operator_element _ _ _ l

lemma insert_read (i : L) (f : SpaceTest) (l r : Words L) :
    ⟪V.ket l,(V.insert i f (V.element r) : E)⟫_ℂ =
      W.slot (dagger W.A l) r i f := by
  rw [V.insert_element,V.value,V.gram]
  exact W.at_slot _ _ _ _

def smeared (i : L) : SpaceTest →ₗ[ℂ] V.domain →ₗ[ℂ] V.domain where
  toFun := V.insert i
  map_add' f g := by
    apply V.by_matrix
    intro l r
    simp only [LinearMap.add_apply,Submodule.coe_add,inner_add_right,V.insert_read,map_add]
  map_smul' c f := by
    apply V.by_matrix
    intro l r
    simp only [RingHom.id_apply,LinearMap.smul_apply,Submodule.coe_smul_of_tower,
      inner_smul_right,V.insert_read,map_smul,smul_eq_mul]

def field : L →ₗ[ℂ] SpaceTest →ₗ[ℂ] V.domain →ₗ[ℂ] V.domain where
  toFun := V.smeared
  map_add' i j := by
    apply LinearMap.ext
    intro f
    change V.insert (i+j) f = V.insert i f + V.insert j f
    apply V.by_matrix
    intro l r
    simp only [LinearMap.add_apply,Submodule.coe_add,inner_add_right,V.insert_read,map_add,
      add_apply]
  map_smul' c i := by
    apply LinearMap.ext
    intro f
    change V.insert (c • i) f = c • V.insert i f
    apply V.by_matrix
    intro l r
    simp only [LinearMap.smul_apply,Submodule.coe_smul_of_tower,inner_smul_right,V.insert_read,
      map_smul,smul_apply,smul_eq_mul]

lemma act (i : L) (f : SpaceTest) (l : Words L) :
    V.field i f (V.element l) = V.element ((i,f)::l) :=
  V.insert_element i f l

lemma adjoint (i : L) (f : SpaceTest) (u v : V.domain) :
    ⟪(V.field i f u : E),(v : E)⟫_ℂ =
      ⟪(u : E),(V.field (W.A i) (Corr.adj f) v : E)⟫_ℂ := by
  refine V.induction (fun x => ⟪(V.field i f x : E),(v : E)⟫_ℂ =
    ⟪(x : E),(V.field (W.A i) (Corr.adj f) v : E)⟫_ℂ) ?_ ?_ ?_ ?_ u
  · intro l
    rw [V.act,V.value,V.value]
    have he := V.operator_read _ _ (W.reverse_move (W.A i) (Corr.adj f)) v l
    refine Eq.trans ?_ he.symm
    rw [W.involution,Corr.adj_involutive]
  · simp
  · intro x y hx hy
    simp only [map_add,Submodule.coe_add,inner_add_left,hx,hy]
  · intro c x hx
    simp only [map_smul,Submodule.coe_smul_of_tower,inner_smul_left,hx]

lemma locality (h : W.Local) (i j : L) (f g : SpaceTest)
    (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g) (hs : Separate f g) (u : V.domain) :
    V.field i f (V.field j g u) = V.field j g (V.field i f u) := by
  have he : (V.field i f).comp (V.field j g) = (V.field j g).comp (V.field i f) := by
    apply V.by_matrix
    intro l r
    simp only [LinearMap.comp_apply,V.act,V.value,V.gram]
    exact h i j f g hf hg hs _ _
  exact DFunLike.congr_fun he u

lemma product (l : Words L) : Wightman.word V.field (V.element []) l = V.element l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨i,f⟩
    rw [Wightman.word,ih,V.act]

lemma recover (l : Words L) :
    ⟪V.ket [],(Wightman.word V.field (V.element []) l : E)⟫_ℂ = W.W l := by
  rw [V.product,V.value,V.gram]
  rfl

end Cyclic

end TensorWightman.QFT.Reconstruction
end
end

section
/-! The affine group acts isometrically on the reconstructed Hilbert
space. Its action on generators determines it everywhere. -/
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Reconstruction
open Profile Last Last.Bochner Wightman
open Corr (SpaceTest)

variable {L : Type} [AddCommGroup L] [Module ℂ L]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {W : Functionals L} (V : Cyclic W.kernel E)

namespace Cyclic
variable [CompleteSpace E] {R : Labels L} (h : W.Covariant R)

omit [CompleteSpace E] in
lemma unit_norm : ‖V.ket []‖ = 1 := by
  have he : ⟪V.ket [],V.ket []⟫_ℂ = 1 := (V.gram [] []).trans W.normalized
  have hz := congrArg Complex.re he
  rw [inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow] at hz
  have hv : ‖V.ket []‖ ^ 2 = 1 := hz
  nlinarith [norm_nonneg (V.ket [])]

def vacuum : Vacuum.State E := ⟨V.ket [],V.unit_norm⟩

include h in
theorem implements (g : Frame) :
    ∃ U : E →ₗᵢ[ℂ] E, ∀ l, U (V.ket l) = V.ket (R.act g l) :=
  gram_embed (a := V.ket) (b := fun l => V.ket (R.act g l))
    (fun i j => by rw [V.gram,V.gram,h.gram]) V.total.test

def action (h : W.Covariant R) (g : Frame) : E →L[ℂ] E :=
  (V.implements h g).choose.toContinuousLinearMap

lemma action_apply (g : Frame) (l : Words L) :
    V.action h g (V.ket l) = V.ket (R.act g l) :=
  (V.implements h g).choose_spec l

lemma norm (g : Frame) (v : E) : ‖V.action h g v‖ = ‖v‖ :=
  (V.implements h g).choose.norm_map v

lemma comp (g k : Frame) :
    V.action h (g*k) = (V.action h g).comp (V.action h k) := by
  apply sub_eq_zero.mp
  apply V.total.annihilates
  intro l
  rw [sub_apply,ContinuousLinearMap.comp_apply,
    V.action_apply,V.action_apply,V.action_apply,R.act_mul,sub_self]

lemma identity : V.action h 1 = ContinuousLinearMap.id ℂ E := by
  apply sub_eq_zero.mp
  apply V.total.annihilates
  intro l
  have he : R.act 1 l = l := by
    change R.act (Frame.move 0) l = l
    rw [R.act_move]
    have hzero (f : SpaceTest) : shiftTest 0 f = f := by
      apply SchwartzMap.ext
      intro x
      rw [shift_value,sub_zero]
    simp [shiftWord,hzero]
  rw [sub_apply,ContinuousLinearMap.id_apply,V.action_apply,he,sub_self]

lemma onto (g : Frame) : Surjective (V.action h g) := by
  intro v
  refine ⟨V.action h g⁻¹ v,?_⟩
  rw [← ContinuousLinearMap.comp_apply,← V.comp,mul_inv_cancel,V.identity]
  rfl

def motion (h : W.Covariant R) : Last.Motion E where
  G := Frame
  coordinates := Frame.coordinates
  pureTranslation := Frame.move
  onStates := V.action h
  composition := V.comp h
  unitary := V.norm h
  productCoordinates := Frame.product
  translationCoordinates := fun _ => ⟨rfl,rfl⟩

lemma fixes (g : Frame) : V.action h g V.vacuum.Ω = V.vacuum.Ω :=
  V.action_apply h g []

lemma translate (x : H4) (l : Words L) :
    (V.motion h).shift x (V.ket l) = V.ket (shiftWord x l) := by
  change V.action h (Frame.move x) _ = _
  rw [V.action_apply,R.act_move]

lemma coefficient (l r : Words L) :
    (fun x => ⟪V.ket l,(V.motion h).shift x (V.ket r)⟫_ℂ) = W.coefficient l r := by
  funext x
  rw [V.translate,V.gram]
  rfl

end Cyclic

end TensorWightman.QFT.Reconstruction
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}

variable {I : Type} {a : I → E} {o : Vacuum.State E}

def Clusters (M : Motion E) (o : Vacuum.State E) (a : I → E) :=
  ∃ x : ℕ → H4, ∀ i j,
    Tendsto (fun n => ⟪a i,M.shift (x n) (a j)⟫_ℂ) atTop
      (𝓝 (⟪a i,o.Ω⟫_ℂ * ⟪o.Ω,a j⟫_ℂ))

lemma Clusters.linear (h : Clusters M o a) :
    ∃ x : ℕ → H4, ∀ j, ∀ v ∈ Submodule.span ℂ (range a),
      Tendsto (fun n => ⟪v,M.shift (x n) (a j)⟫_ℂ) atTop
        (𝓝 (⟪v,o.Ω⟫_ℂ * ⟪o.Ω,a j⟫_ℂ)) := by
  obtain ⟨x,hx⟩ := h
  refine ⟨x,?_⟩
  intro j v hv
  refine TensorWightman.span_induction (p := fun v =>
    Tendsto (fun n => ⟪v,M.shift (x n) (a j)⟫_ℂ) atTop
      (𝓝 (⟪v,o.Ω⟫_ℂ * ⟪o.Ω,a j⟫_ℂ))) hv ?_ ?_ ?_ ?_
  · rintro _ ⟨i,rfl⟩
    exact hx i j
  · simp
  · intro v w h₁ h₂
    simp only [inner_add_left,add_mul]
    exact h₁.add h₂
  · intro c v h₁
    simp only [inner_smul_left,mul_assoc]
    exact h₁.const_mul _

lemma Clusters.fixed_pair (h : Clusters M o a) (hd : Total a)
    (hu : ∀ x, M.shift x u = u) (j : I) :
    ⟪u,a j⟫_ℂ = ⟪u,o.Ω⟫_ℂ * ⟪o.Ω,a j⟫_ℂ := by
  obtain ⟨x,hx⟩ := h.linear
  have hc : IsClosed {v : E |
      ‖⟪u,a j⟫_ℂ - ⟪v,o.Ω⟫_ℂ * ⟪o.Ω,a j⟫_ℂ‖ ≤ ‖u-v‖ * ‖a j‖} :=
    isClosed_le (continuous_const.sub
      ((continuous_id.inner continuous_const).mul continuous_const)).norm
      ((continuous_const.sub continuous_id).norm.mul continuous_const)
  have he : ∀ v ∈ Submodule.span ℂ (range a),
      ‖⟪u,a j⟫_ℂ - ⟪v,o.Ω⟫_ℂ * ⟪o.Ω,a j⟫_ℂ‖ ≤ ‖u-v‖ * ‖a j‖ := by
    intro v hv
    apply le_of_tendsto ((tendsto_const_nhds (x := ⟪u,a j⟫_ℂ)).sub (hx j v hv)).norm
    filter_upwards with n
    have hh : ⟪u,M.shift (x n) (a j)⟫_ℂ = ⟪u,a j⟫_ℂ := by
      simpa only [hu,neg_neg] using! (M.move_shift (-x n) u (a j)).symm
    rw [← hh,← inner_sub_left]
    exact (norm_inner_le_norm _ _).trans_eq (by rw [M.shift_norm])
  have hz : ‖⟪u,a j⟫_ℂ - ⟪u,o.Ω⟫_ℂ * ⟪o.Ω,a j⟫_ℂ‖ ≤ ‖u-u‖ * ‖a j‖ :=
    closure_minimal he hc (hd u)
  rw [sub_self,norm_zero,zero_mul] at hz
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hz (norm_nonneg _)))

theorem Clusters.unique (h : Clusters M o a) (hd : Total a) (u : E)
    (hu : ∀ x, M.shift x u = u) : ∃ c : ℂ, c • o.Ω = u := by
  refine ⟨⟪o.Ω,u⟫_ℂ,sub_eq_zero.mp (hd.test _ ?_)⟩
  intro j
  rw [← inner_conj_symm,inner_sub_left,inner_smul_left,inner_conj_symm,h.fixed_pair hd hu j,
    sub_self,map_zero]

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
open Bochner

variable {I : Type} {a : I → E} {o : Vacuum.State E}

structure VacuumTests (M : Motion E) (o : Vacuum.State E) (a : I → E) : Prop where
  total : Total a
  fixes : ∀ x, M.shift x o.Ω = o.Ω
  continuous : ∀ i, ContinuousAt (fun x => ⟪a i,M.shift x (a i)⟫_ℂ) 0
  forward : ∀ i, SpectralZero (fun x => ⟪a i,M.shift x (a i)⟫_ℂ) futureSetᶜ
  cluster : Clusters M o a

namespace VacuumTests
variable (t : VacuumTests M o a)

omit [CompleteSpace E] in
lemma regular (t : VacuumTests M o a) (u : E) : Regular M u :=
  t.total.regular t.continuous u

def scalar (t : VacuumTests M o a) : ScalarLaws M := laws t.regular

theorem vanishing (hs : IsOpen S) (u : E) :
    SpectralZero (fun x => ⟪u,M.shift x u⟫_ℂ) S ↔ t.scalar.μ u S = 0 :=
  (t.regular u).spectral_zero_iff hs

theorem absent (hs : IsOpen S) (u : E) :
    SpectralZero (fun x => ⟪u,M.shift x u⟫_ℂ) S ↔ t.scalar.P S u = 0 := by
  rw [t.vanishing hs]
  have he := t.scalar.mass hs.measurableSet u
  constructor
  · intro hz
    rw [hz,ENNReal.toReal_zero] at he
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp he)
  · intro hz
    rw [hz,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at he
    exact (ENNReal.toReal_eq_zero_iff _).mp he.symm |>.resolve_right (measure_ne_top _ _)

theorem excluded (hs : IsOpen S) :
    t.scalar.P S = 0 ↔ ∀ i, SpectralZero (fun x => ⟪a i,M.shift x (a i)⟫_ℂ) S := by
  constructor
  · intro h i
    rw [t.absent hs,h]
    rfl
  · exact fun h => t.total.annihilates (fun i => (t.absent hs _).mp (h i))

def data (t : VacuumTests M o a) : Data E where
  M := M
  J := t.scalar.joint
  o := o
  spectralRepresentation := t.scalar.law
  positiveEnergy := (t.excluded future_closed.isOpen_compl).mpr t.forward
  uniqueVacuum := t.cluster.unique t.total
  vacuumInvariant := t.fixes

theorem unique_measure (J : Joint E) (hJ : ∀ v, Law M v (J.diagonal v)) (hS : MeasurableSet S) :
    J.projection S = t.data.J.projection S :=
  t.scalar.canonical J hJ hS

end VacuumTests

end TensorWightman.QFT.Last
end
end

section
/-! Scalar spectrum condition and clustering. The vacuum vector,
strongly continuous translations and the full spectral resolution
are constructed from the data on words. -/
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Reconstruction
open Profile Last Last.Bochner Wightman
open Corr (SpaceTest)

variable {L : Type} [AddCommGroup L] [Module ℂ L]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {W : Functionals L} (V : Cyclic W.kernel E)
variable {R : Labels L}

/-- Translation tests on single words suffice, regardless of their length.
The sequence in the cluster test is the same for all words. -/
structure Conditions (W : Functionals L) (R : Labels L) : Prop where
  covariant : W.Covariant R
  locality : W.Local
  forward : ∀ l, SpectralZero (W.coefficient l l) Last.futureSetᶜ
  cluster : ∃ x : ℕ → H4, ∀ l r, Tendsto (fun n => W.coefficient l r (x n))
    atTop (𝓝 (conj (W.W l) * W.W r))

namespace Cyclic
variable [CompleteSpace E] (h : Conditions W R)

lemma cluster (h : Conditions W R) :
    Clusters (V.motion h.covariant) V.vacuum V.ket := by
  obtain ⟨x,hx⟩ := h.cluster
  refine ⟨x,fun l r => ?_⟩
  have hl : ⟪V.ket l,V.vacuum.Ω⟫_ℂ = conj (W.W l) :=
    (V.gram l []).trans (by simp [Functionals.kernel,W.adjoint])
  have hr : ⟪V.vacuum.Ω,V.ket r⟫_ℂ = W.W r := V.gram [] r
  rw [hl,hr]
  simpa only [V.translate,V.gram] using!
    (show Tendsto (fun n => W.kernel l (shiftWord (x n) r)) atTop
      (𝓝 (conj (W.W l) * W.W r)) from hx l r)

theorem tests (h : Conditions W R) :
    VacuumTests (V.motion h.covariant) V.vacuum V.ket where
  total := V.total
  fixes x := V.fixes h.covariant (Frame.move x)
  continuous l := by
    rw [V.coefficient]
    exact (W.continuous_coefficient _ _).continuousAt
  forward l := by
    rw [V.coefficient]
    exact h.forward _
  cluster := V.cluster h

def data (h : Conditions W R) := (V.tests h).data

lemma strong_translation (u : E) :
    Continuous (fun x => (V.data h).M.shift x u) := (V.tests h).regular u

lemma state_unique (u : E) (hu : ∀ x, (V.data h).M.shift x u = u) :
    ∃ c : ℂ, c • V.ket [] = u := (V.data h).uniqueVacuum u hu

lemma positive_energy :
    (V.data h).J.projection Last.futureSetᶜ = 0 := (V.data h).positiveEnergy

lemma coefficient_eq (l r : Words L) :
    (fun x => ⟪V.ket l,(V.data h).M.shift x (V.ket r)⟫_ℂ) = W.coefficient l r :=
  V.coefficient h.covariant l r

end Cyclic

end TensorWightman.QFT.Reconstruction
end
end
