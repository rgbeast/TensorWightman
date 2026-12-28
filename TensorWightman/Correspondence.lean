module

public import TensorWightman.Equivalence

@[expose] public section

/-!
# The distribution and word presentations determine one another

A cyclic field model determines a joint tempered distribution, independent
of any choice of a tensor basis. Conversely, every admissible word
functional determines exactly one joint distribution. Both inverse
identities include the adjoint on labels.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.JointVacuum
open Profile Tube Wightman Reconstruction
open Corr (SpaceTest)

variable {L : Type} [AddCommGroup L] [Module ℂ L] {n : ℕ} {R : Labels L}

lemma words_ext {V W : Functionals L} (ha : V.A = W.A)
    (he : V.W = W.W) : V = W := by
  cases V
  cases W
  congr

lemma Distributions.ext {S T : Distributions L} (ha : S.A = T.A)
    (he : ∀ {n : ℕ} (i : Fin n → L), S.D i = T.D i) : S = T := by
  have hd : @Distributions.D _ _ _ S = @Distributions.D _ _ _ T := funext fun _ => funext fun i => he i
  cases S
  cases T
  congr

lemma Distributions.words_injective :
    Injective (fun S : Distributions L => S.words) := by
  intro S T h
  change S.words = T.words at h
  refine Distributions.ext (congrArg Functionals.A h) ?_
  intro n i
  apply product_ext
  intro f
  rw [← S.on_product,← T.on_product,h]

lemma label_linear {W : Functionals L}
    {D : ∀ {k : ℕ}, (Fin k → L) → JointTest k →L[ℂ] ℂ}
    (h : ∀ {k : ℕ} (i : Fin k → L) (f : Fin k → SpaceTest),
      D i (product f) = W.W (wordAt i f)) (i : Fin n → L) (j : Fin n) :
    ∃ B : L →ₗ[ℂ] JointTest n →L[ℂ] ℂ, ∀ u, D (update i j u) = B u := by
  let B : L →ₗ[ℂ] JointTest n →L[ℂ] ℂ := {
    toFun := fun u => D (update i j u)
    map_add' := by
      intro u v
      apply product_ext
      intro f
      obtain ⟨l,r,he⟩ := split_label i f j
      simp only [add_apply,h,he,W.at_slot,map_add]
    map_smul' := by
      intro c u
      apply product_ext
      intro f
      obtain ⟨l,r,he⟩ := split_label i f j
      simp only [RingHom.id_apply,smul_apply,h,he,W.at_slot,map_smul] }
  exact ⟨B,fun _ => rfl⟩

namespace Model
variable (M : Model L) (hi : Involutive M.fields.adjointLabel)

def functionals (hi : Involutive M.fields.adjointLabel) : Functionals L where
  W := M.fields.vacuumWord
  A := M.fields.adjointLabel
  involution := hi
  normalized := M.data.o.normalized
  positive := by
    simp_rw [← Original.matrix]
    exact Original.positive _
  slots l r := ⟨Original.slots M.fields l r,fun _ _ => rfl⟩

theorem packet_gram (a b : PositionPacket L) :
    spatialPairing (fun {_} i => M.distribution i) M.fields.adjointLabel a b =
      ⟪M.state a.labels a.test,M.state b.labels b.test⟫_ℂ := by
  let D := Lists.Cut.atLength a.size b.size
  change M.distribution (D.join (M.fields.adjointLabel ∘ a.labels) b.labels)
    (cross D a.test b.test) = _
  change ⟪M.data.o.Ω,M.fields.system.positions _ (toMomentum _ (cross D a.test b.test))⟫_ℂ = _
  rw [cross_momentum]
  exact (M.fields.system.adjoint_kernel D a.labels b.labels
    (toMomentum _ a.test) (toMomentum _ b.test)).symm

/-- Joint spacetime distributions for a multiplet with an involutive adjoint. -/
def distributions (hi : Involutive M.fields.adjointLabel) : Distributions L where
  D := M.distribution
  A := M.fields.adjointLabel
  involution := hi
  linear := label_linear (W := M.functionals hi) (D := fun {_} i => M.distribution i)
    M.distribution_product
  normalized := by
    rw [M.distribution_product,wordAt_zero]
    exact M.data.o.normalized
  positive := by
    rw [show spatialPairing (fun {_} i => M.distribution i) M.fields.adjointLabel =
      (fun a b => ⟪M.state a.labels a.test,M.state b.labels b.test⟫_ℂ) from
        funext fun a => funext fun b => M.packet_gram a b]
    exact Original.positive (fun a : PositionPacket L => M.state a.labels a.test)

lemma distributions_words : (M.distributions hi).words = M.functionals hi := by
  refine words_ext rfl ?_
  funext l
  have h {k : ℕ} (i : Fin k → L) (f : Fin k → SpaceTest) :
      (M.distributions hi).words.W (wordAt i f) = M.fields.vacuumWord (wordAt i f) :=
    ((M.distributions hi).on_product i f).trans (M.distribution_product i f)
  simpa only [word_get] using! h (fun j => (l.get j).1) (fun j => (l.get j).2)

lemma realizes_distributions (hc : Cluster.Compatible M.fields R) :
    M.Realizes (M.distributions hi) R where
  adjoint := rfl
  adjoint_action g := hc.adjoint g.lin
  action := hc.labels
  vacuum := fun _ => rfl

theorem standard (hc : Cluster.Compatible M.fields R) :
    (M.distributions hi).Standard R :=
  (M.distributions hi).standard_iff_realizable.mpr ⟨M,M.realizes_distributions hi hc⟩

end Model

variable {W : Functionals L} (h : Conditions W R)

/-- GNS model constructed solely from a word functional. -/
def model (h : Conditions W R) : Model L where
  Space := W.Hilbert
  data := Functionals.physical h
  fields := Functionals.observables h

def extend (h : Conditions W R) : Distributions L :=
  (model h).distributions W.involution

theorem extend_words : (extend h).words = W := by
  erw [extend,Model.distributions_words (model h) W.involution]
  exact words_ext rfl (Functionals.recovers h)

theorem extend_standard : (extend h).Standard R := by
  rw [Distributions.standard_iff_conditions,extend_words]
  exact h

theorem extend_product (i : Fin n → L) (f : Fin n → SpaceTest) :
    (extend h).D i (product f) = W.W (wordAt i f) := by
  rw [← Distributions.on_product,extend_words]

include h in
theorem unique_extension : ∃! S : Distributions L, S.words = W :=
  ⟨extend h,extend_words h,fun _ he => Distributions.words_injective (he.trans (extend_words h).symm)⟩

/-- Restriction and extension as mutually inverse maps on admissible data. -/
def correspondence (R : Labels L) :
    {S : Distributions L // S.Standard R} ≃ {W : Functionals L // Conditions W R} where
  toFun S := ⟨S.val.words,S.val.standard_iff_conditions.mp S.property⟩
  invFun W := ⟨extend W.property,extend_standard W.property⟩
  left_inv S := Subtype.ext (Distributions.words_injective
    (extend_words (S.val.standard_iff_conditions.mp S.property)))
  right_inv W := Subtype.ext (extend_words W.property)

end TensorWightman.QFT.JointVacuum
