module

public import TensorWightman.Reconstruction

@[expose] public section

/-! Vacuum recovery and uniqueness up to a unitary equivalence. -/
section
/-! Recover scalar functionals from common-domain fields. Positivity,
the scalar slot condition and the adjoint operation follow from
their Hilbert space interpretation. -/
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Reconstruction
open Profile Last Last.Bochner Wightman
open Corr (SpaceTest)
open Wightman.FieldsOn
variable {L E : Type} [AddCommGroup L] [Module ℂ L]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {d : Last.Data E} {Tag : Type} {r : Tag → ℕ}
    {F : FieldsOn d L} (C : F.Components r)

namespace Original

omit [CompleteSpace E] in
lemma positive {I : Type} (a : I → E) : KernelPositive (fun i j => ⟪a i,a j⟫_ℂ) := by
  intro f
  let u := f.sum fun i x => x • a i
  have he : form (fun i j => ⟪a i,a j⟫_ℂ) f f = ⟪u,u⟫_ℂ := by
    simp only [form,u,Finsupp.sum,sum_inner,inner_smul_left]
    simp only [inner_sum,inner_smul_right]
  rw [he]
  exact ⟨inner_self_nonneg (𝕜 := ℂ) (x := u),inner_self_im (𝕜 := ℂ) u⟩

include C in
lemma involution : Involutive F.adjointLabel := by
  intro i
  have hi : i ∈ Submodule.span ℂ (range C.C) := C.span.symm ▸ Submodule.mem_top
  refine TensorWightman.span_induction (p := fun i => F.adjointLabel (F.adjointLabel i) = i) hi
    ?_ ?_ ?_ ?_
  · rintro _ ⟨j,rfl⟩
    rw [C.hermitian,C.hermitian]
  · simp
  · intro a b ha hb
    rw [map_add,map_add,ha,hb]
  · intro c v hv
    rw [map_smulₛₗ,map_smulₛₗ,starRingEnd_self_apply,hv]

variable (F) in
lemma matrix (l r : Words L) :
    ⟪(F.polynomial l : E),(F.polynomial r : E)⟫_ℂ =
      F.vacuumWord (dagger F.adjointLabel l ++ r) :=
  F.move_left l r

variable (F) in
lemma polynomial_cons (i : L) (f : SpaceTest) (l : Words L) :
    F.polynomial ((i,f)::l) = F.field i f (F.polynomial l) := rfl

variable (F) in
def product : Words L → F.domain →ₗ[ℂ] F.domain
  | [] => LinearMap.id
  | (i,f)::l => (F.field i f).comp (product l)

variable (F) in
lemma product_apply (l r : Words L) : F.polynomial (l ++ r) = product F l (F.polynomial r) := by
  induction l with
  | nil => rfl
  | cons p l hi =>
    rcases p with ⟨i,f⟩
    rw [List.cons_append,polynomial_cons,hi,product,LinearMap.comp_apply]

variable (F) in
def scalar (l : Words L) : F.domain →ₗ[ℂ] ℂ :=
  (innerSL ℂ d.o.Ω).toLinearMap.comp (F.domain.subtype.comp (product F l))

variable (F) in
lemma scalar_at (l r : Words L) (i : L) (f : SpaceTest) :
    F.vacuumWord (l ++ (i,f)::r) = scalar F l (F.field i f (F.polynomial r)) := by
  rw [vacuumWord,product_apply,polynomial_cons]
  rfl

variable (F) in
def evaluation (l r : Words L) (i : L) : SpaceTest →L[ℂ] ℂ where
  toFun f := F.vacuumWord (l ++ (i,f)::r)
  map_add' f g := by simp only [scalar_at,map_add,LinearMap.add_apply]
  map_smul' c f := by simp only [scalar_at,map_smul,LinearMap.smul_apply,RingHom.id_apply]
  cont := F.tempered l r i

variable (F) in
def slots (l r : Words L) : L →ₗ[ℂ] SpaceTest →L[ℂ] ℂ where
  toFun := evaluation F l r
  map_add' i j := by
    apply ContinuousLinearMap.ext
    intro f
    change F.vacuumWord (_ ++ (i+j,f)::_) = F.vacuumWord _ + F.vacuumWord _
    simp only [scalar_at,map_add,LinearMap.add_apply]
  map_smul' c i := by
    apply ContinuousLinearMap.ext
    intro f
    change F.vacuumWord (_ ++ (c • i,f)::_) = c • F.vacuumWord _
    simp only [scalar_at,map_smul,LinearMap.smul_apply]

def functionals (C : F.Components r) : Functionals L where
  W := F.vacuumWord
  A := F.adjointLabel
  involution := involution C
  normalized := d.o.normalized
  positive := by
    simp_rw [← matrix]
    exact positive _
  slots l r := ⟨slots F l r,fun _ _ => rfl⟩

def realization (C : F.Components r) : Cyclic (functionals C).kernel E where
  ket l := (F.polynomial l : E)
  total := F.cyclic
  gram := matrix F

lemma local_test : (functionals C).Local := by
  intro i j f g hf hg hs l r
  change F.vacuumWord (l ++ (i,f)::(j,g)::r) = F.vacuumWord (l ++ (j,g)::(i,f)::r)
  rw [scalar_at,scalar_at,polynomial_cons,polynomial_cons,F.locality i j f g hf hg hs]

end Original

end TensorWightman.QFT.Reconstruction
end
end

section
/-! The cyclic realization is unique up to a unique unitary carrying
each word to the corresponding word. This map intertwines the fields
on the polynomial domains and the full affine group. -/
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Reconstruction
open Profile Last Last.Bochner Wightman
open Corr (SpaceTest)

variable {L : Type} [AddCommGroup L] [Module ℂ L]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {W : Functionals L} (V : Cyclic W.kernel E)
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace E] [CompleteSpace F] (Y : Cyclic W.kernel F)
    {R : Labels L} (h : Conditions W R)

namespace Cyclic

omit [CompleteSpace E] [CompleteSpace F] in
lemma agrees {A B : E →ₗ[ℂ] F} (ca : Continuous A) (cb : Continuous B)
    (he : ∀ l, A (V.ket l) = B (V.ket l)) (x : E) : A x = B x := by
  have hh : V.domain ≤ LinearMap.ker (A-B) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    exact sub_eq_zero.mpr (he l)
  exact closure_minimal (show (V.domain : Set E) ⊆ {u | A u = B u}
    from fun _ hu => sub_eq_zero.mp (hh hu)) (isClosed_eq ca cb) (V.total x)

theorem unitary : ∃! U : E ≃ₗᵢ[ℂ] F, ∀ l, U (V.ket l) = Y.ket l := by
  obtain ⟨U,hU⟩ := Gram.unitary (a := V.ket) (b := Y.ket)
    (fun i j => (V.gram i j).trans (Y.gram i j).symm) V.total.test Y.total.test
  refine ⟨U,hU,fun A hA => ?_⟩
  apply LinearIsometryEquiv.ext
  exact V.agrees (A := A.toLinearEquiv.toLinearMap) (B := U.toLinearEquiv.toLinearMap)
    A.continuous U.continuous (fun l => (hA l).trans (hU l).symm)

def identify : E ≃ₗᵢ[ℂ] F := (V.unitary Y).exists.choose

lemma identify_word (l : Words L) : V.identify Y (V.ket l) = Y.ket l :=
  (V.unitary Y).exists.choose_spec l

lemma identify_vacuum : V.identify Y V.vacuum.Ω = Y.vacuum.Ω :=
  V.identify_word Y []

lemma identify_inverse : (V.identify Y).symm = Y.identify V := by
  apply (Y.unitary V).unique _ (Y.identify_word V)
  intro l
  exact (V.identify Y).symm_apply_eq.mpr (V.identify_word Y l).symm

lemma identify_mem : MapsTo (V.identify Y) (V.domain : Set E) Y.domain := by
  intro x hx
  have hs : V.domain ≤ Y.domain.comap (V.identify Y).toLinearEquiv.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    change V.identify Y (V.ket l) ∈ Y.domain
    rw [V.identify_word]
    exact (Y.element _).2
  exact hs hx

def transport : V.domain →ₗ[ℂ] Y.domain :=
  ((V.identify Y).toLinearEquiv.toLinearMap.comp V.domain.subtype).codRestrict
    Y.domain (fun v => V.identify_mem Y v.2)

lemma transport_element (l : Words L) : V.transport Y (V.element l) = Y.element l :=
  Subtype.ext (V.identify_word Y l)

lemma intertwines_field (i : L) (f : SpaceTest) (u : V.domain) :
    V.transport Y (V.field i f u) = Y.field i f (V.transport Y u) := by
  have he : (V.transport Y).comp (V.field i f) = (Y.field i f).comp (V.transport Y) := by
    apply V.on_elements
    intro l
    simp only [LinearMap.comp_apply,V.act,Y.act,V.transport_element]
  exact DFunLike.congr_fun he u

lemma intertwines_motion (g : Frame) (u : E) :
    V.identify Y (V.action h.covariant g u) = Y.action h.covariant g (V.identify Y u) := by
  let A := (V.identify Y).toLinearIsometry.toContinuousLinearMap
  let B := A.comp (V.action h.covariant g)
  let D := (Y.action h.covariant g).comp A
  refine V.agrees (A := B.toLinearMap) (B := D.toLinearMap) B.continuous D.continuous ?_ u
  intro l
  change V.identify Y (V.action _ g _) = Y.action _ g (V.identify Y _)
  rw [V.action_apply,V.identify_word,V.identify_word,Y.action_apply]

lemma intertwines_shift (x : H4) (u : E) :
    V.identify Y ((V.data h).M.shift x u) = (Y.data h).M.shift x (V.identify Y u) :=
  V.intertwines_motion Y h (Frame.move x) u

end Cyclic

end TensorWightman.QFT.Reconstruction
end
end

section
/-! Compatibility of the unique word-preserving unitary with all
Borel projections and with the graph of the physical generator. -/
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Reconstruction
open Profile Last Last.Bochner Wightman
open Corr (SpaceTest)

variable {L : Type} [AddCommGroup L] [Module ℂ L]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {W : Functionals L} (V : Cyclic W.kernel E)
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace E] [CompleteSpace F] (Y : Cyclic W.kernel F)
    {R : Labels L} (h : Conditions W R)

namespace Cyclic

lemma same_coefficient (x : H4) (u v : E) :
    ⟪u,(V.data h).M.shift x v⟫_ℂ =
    ⟪V.identify Y u,(Y.data h).M.shift x (V.identify Y v)⟫_ℂ := by
  rw [← V.intertwines_shift,(V.identify Y).inner_map_map]

lemma same_law (u : E) :
    (V.data h).J.diagonal u = (Y.data h).J.diagonal (V.identify Y u) := by
  apply wave_unique
  intro x
  rw [(V.data h).spectralRepresentation,(Y.data h).spectralRepresentation]
  exact V.same_coefficient Y h x u u

lemma intertwines_projection {S : Set H4} (hS : MeasurableSet S) (u : E) :
    V.identify Y ((V.data h).J.projection S u) =
      (Y.data h).J.projection S (V.identify Y u) := by
  apply ext_inner_right ℂ
  intro w
  obtain ⟨v,rfl⟩ := (V.identify Y).surjective w
  rw [(V.identify Y).inner_map_map]
  let a := (V.tests h).scalar
  let b := (Y.tests h).scalar
  change ⟪a.P S u,v⟫_ℂ = ⟪b.P S (V.identify Y u),V.identify Y v⟫_ℂ
  rw [a.P_apply hS,b.P_apply hS,(a.law _).cross_set,(b.law _).cross_set]
  apply weighted_eq ((a.law _).cross_int _) ((b.law _).cross_int _) _ hS
  intro x
  rw [(a.law _).cross_wave,(b.law _).cross_wave]
  exact V.same_coefficient Y h x u v

variable {H : E →ₗ.[ℂ] E} {K : F →ₗ.[ℂ] F}

lemma transport_graph (hu : Generates (V.data h) H) (hk : Generates (Y.data h) K)
    {u v : E} (huv : (u,v) ∈ H.graph) : (V.identify Y u,V.identify Y v) ∈ K.graph := by
  apply (hk _ _).mpr
  let A := (V.identify Y).toLinearIsometry.toContinuousLinearMap
  have hd := (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 ((hu u v).mp huv)
  change HasDerivAt (fun t => V.identify Y ((V.data h).M.shift (Last.pos (t,0)) u))
    (V.identify Y (Complex.I • v)) 0 at hd
  simp only [V.intertwines_shift,map_smul] at hd
  exact hd

theorem intertwines_generator (hu : Generates (V.data h) H) (hk : Generates (Y.data h) K)
    (u v : E) : (u,v) ∈ H.graph ↔ (V.identify Y u,V.identify Y v) ∈ K.graph := by
  refine ⟨V.transport_graph Y h hu hk,fun hp => ?_⟩
  have he := Y.transport_graph V h hk hu hp
  rwa [← V.identify_inverse,LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.symm_apply_apply] at he

end Cyclic

end TensorWightman.QFT.Reconstruction
end
end

section
/-! Compatibility with a given operator representation. On the
polynomial core the fields agree exactly. For translations, the
joint resolution and generator need no additional compatibility
assumptions with the reconstructed operators. -/
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Reconstruction
open Profile Last Last.Bochner Wightman
open Corr (SpaceTest)
open Wightman.FieldsOn
variable {L E : Type} [AddCommGroup L] [Module ℂ L]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {d : Last.Data E} {Tag : Type} {r : Tag → ℕ}
    {F : FieldsOn d L} (C : F.Components r)

namespace Original

theorem fields_agree (i : L) (f : SpaceTest) :
    (realization C).field i f = F.restrictedAt i f := by
  apply (realization C).on_elements
  intro l
  rw [Cyclic.act]
  rfl

variable (F) in
lemma translated_tests (x : H4) (f : SpaceTest) :
    F.translated x f = shiftTest x f := by
  apply SchwartzMap.ext
  intro p
  rw [translated,F.pullback,(d.M.translationCoordinates x).1,
    (d.M.translationCoordinates x).2,shift_value]
  rfl

include C in
lemma translation (x : H4) (l : Words L) :
    d.M.shift x (F.polynomial l : E) = (F.polynomial (shiftWord x l) : E) := by
  let g := d.M.pureTranslation x
  have he (f : SpaceTest) : F.onTests g f = shiftTest x f := translated_tests F _ _
  have hi (i : L) : F.onLabels g i = i := (C.family.generators C.span).fixed x i
  induction l with
  | nil => exact F.fixes g
  | cons a l ih =>
    rcases a with ⟨i,f⟩
    have hv : (⟨d.M.onStates g (F.polynomial l),F.invariant g (F.polynomial l).2⟩ : F.domain) =
        F.polynomial (shiftWord x l) := Subtype.ext ih
    change d.M.onStates g (F.field i f (F.polynomial l) : E) = _
    rw [F.covariance,hi,he,hv,shift_cons,polynomial_cons]

lemma coefficient (l j : Words L) :
    (functionals C).coefficient l j =
      (fun x => ⟪(F.polynomial l : E),d.M.shift x (F.polynomial j : E)⟫_ℂ) := by
  funext x
  rw [translation C,matrix]
  rfl

theorem forward (l : Words L) :
    SpectralZero ((functionals C).coefficient l l) Last.futureSetᶜ := by
  rw [coefficient]
  have hh : Law d.M (F.polynomial l : E) (d.J.diagonal (F.polynomial l)) :=
    d.spectralRepresentation _
  apply hh.mixed_zero
  apply (null_projection d Last.future_closed.isOpen_compl.measurableSet _).mpr
  rw [d.positiveEnergy]
  rfl

variable {R : Labels L} (h : Conditions (functionals C) R)

theorem translations_agree (x : H4) :
    ((realization C).data h).M.shift x = d.M.shift x := by
  apply sub_eq_zero.mp
  apply (realization C).total.annihilates
  intro l
  rw [sub_apply]
  apply sub_eq_zero.mpr
  exact ((realization C).translate h.covariant x l).trans (translation C x l).symm

theorem projections_agree {S : Set H4} (hs : MeasurableSet S) :
    ((realization C).data h).J.projection S = d.J.projection S := by
  symm
  apply ((realization C).tests h).unique_measure d.J _ hs
  intro u x
  change Last.charFun _ _ = ⟪u,((realization C).data h).M.shift x u⟫_ℂ
  rw [translations_agree]
  exact d.spectralRepresentation u x

theorem generator_agrees (H : E →ₗ.[ℂ] E) :
    Generates ((realization C).data h) H ↔ Generates d H := by
  have he (u : E) : (fun t : ℝ => ((realization C).data h).M.shift (Last.pos (t,0)) u) =
      (fun t : ℝ => d.M.shift (Last.pos (t,0)) u) := by
    funext t
    rw [translations_agree]
  unfold Generates
  refine forall_congr' fun u => forall_congr' fun v => ?_
  exact iff_congr Iff.rfl (iff_of_eq (congrArg (fun f : ℝ → E =>
    HasDerivAt f (Complex.I • v) 0) (he u)))

end Original

end TensorWightman.QFT.Reconstruction
end
end

section
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Reconstruction
open Profile Last Last.Bochner Wightman
open Corr (SpaceTest)

variable {L : Type} [AddCommGroup L] [Module ℂ L]
    {W : Functionals L}
    {R : Labels L} {Tag : Type} {r : Tag → ℕ}
open Flux (Ix)
open Null (U)
open Fields (Index basis realBoost)

open Wightman.FieldsOn

namespace Functionals
variable {G : Set L} {D : ℝ} (h : Conditions W R)

abbrev Hilbert (W : Functionals L) := W.space.Space

def physical (h : Conditions W R) : Last.Data W.Hilbert := W.space.vectors.data h

def observables (h : Conditions W R) : FieldsOn (physical h) L := W.space.vectors.fields h

def components (h : Conditions W R) (C : Components W R r) : (observables h).Components r :=
  W.space.vectors.components h C

theorem recovers : (observables h).vacuumWord = W.W := W.space.vectors.vacuum_words h

end Functionals

end TensorWightman.QFT.Reconstruction
end
end
