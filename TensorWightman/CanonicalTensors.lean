module

public import TensorWightman.TensorLaw

@[expose] public section

/-!
# A canonical tensor label space

For a species of rank r take the complex span of its 4^r components.
Use the algebraic direct sum over species. The action, linear
inverses, conjugate-linear involution, matrix coefficients and boost
law are constructed here and require no hypotheses on a field model.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.TensorLabels
open Profile Reconstruction Wightman
open Fields (Args Index basis act)

variable {Tag : Type} {r : Tag → ℕ}

/-- Formal finite linear combinations of component labels. -/
abbrev Space (r : Tag → ℕ) := Index r →₀ ℂ

def component (i : Index r) : Space r := Finsupp.single i 1

theorem span (r : Tag → ℕ) : Submodule.span ℂ (range (component (r := r))) = ⊤ := by
  simpa only [Finsupp.coe_basisSingleOne,component] using!
    (Finsupp.basisSingleOne : Module.Basis (Index r) ℂ (Space r)).span_eq

def adjoint (r : Tag → ℕ) : Space r →ₛₗ[starRingEnd ℂ] Space r where
  toFun := Finsupp.mapRange (starRingEnd ℂ) (map_zero _)
  map_add' := by intro x y; ext1 i; simp
  map_smul' := by intro c x; ext1 i; simp

lemma adjoint_apply (u : Space r) (i : Index r) : adjoint r u i = conj (u i) := rfl

lemma hermitian (i : Index r) : adjoint r (component i) = component i := by
  simp [adjoint,component,Finsupp.mapRange_single]

theorem involutive (r : Tag → ℕ) : Involutive (adjoint r) := by
  intro u
  ext1 i
  rw [adjoint_apply,adjoint_apply,starRingEnd_self_apply]

def transform (r : Tag → ℕ) (a : Last.Proper) : Space r →ₗ[ℂ] Space r :=
  Finsupp.linearCombination ℂ (fun i => contract component (act (vector a) (basis i)))

lemma transform_component (a : Last.Proper) (i : Index r) :
    transform r a (component i) = contract component (act (vector a) (basis i)) := by
  simp only [transform,component,Finsupp.linearCombination_single,one_smul]

lemma transform_polarized (a : Last.Proper) (u : Args r) :
    transform r a (contract component u) = contract component (act (vector a) u) :=
  transform_contract _ a (transform r a) (transform_component a) u

lemma on_components {L : Type} [AddCommGroup L] [Module ℂ L]
    {f g : Space r →ₗ[ℂ] L} (h : ∀ i, f (component i) = g (component i)) : f = g := by
  apply (Finsupp.basisSingleOne : Module.Basis (Index r) ℂ (Space r)).ext
  simpa only [Finsupp.coe_basisSingleOne,component] using! h

lemma transform_identity (u : Space r) : transform r Frame.idLin u = u := by
  have he : transform r Frame.idLin = LinearMap.id := by
    apply on_components
    intro i
    have hd : act (vector Frame.idLin) (basis i) = basis i := by
      simp only [act,vector_id]
    rw [transform_component,hd,contract_basis]
    rfl
  rw [he]
  rfl

theorem transform_product (a b : Last.Proper) (u : Space r) :
    transform r (Frame.mulLin a b) u = transform r a (transform r b u) := by
  have he : transform r (Frame.mulLin a b) = (transform r a).comp (transform r b) := by
    apply on_components
    intro i
    rw [LinearMap.comp_apply,transform_component,transform_component,transform_polarized]
    simp only [act,vector_mul]
  exact DFunLike.congr_fun he u

def representation (r : Tag → ℕ) (a : Last.Proper) : Space r ≃ₗ[ℂ] Space r where
  toLinearMap := transform r a
  invFun := transform r (Frame.invLin a)
  left_inv := by
    intro u
    change transform r (Frame.invLin a) (transform r a u) = u
    have he : Frame.mulLin (Frame.invLin a) a = Frame.idLin := Subtype.ext (inv_mul_cancel a.val)
    rw [← transform_product,he,transform_identity]
  right_inv := by
    intro u
    change transform r a (transform r (Frame.invLin a) u) = u
    have he : Frame.mulLin a (Frame.invLin a) = Frame.idLin := Subtype.ext (mul_inv_cancel a.val)
    rw [← transform_product,he,transform_identity]

def labels (r : Tag → ℕ) : Labels (Space r) where
  transform := representation r
  product := transform_product

def canonical (r : Tag → ℕ) : Family r (adjoint r) (labels r) where
  C := component
  hermitian := hermitian
  span := span r
  law := transform_component

theorem regular (r : Tag → ℕ) : (labels r).Regular := (canonical r).regular

theorem compatible (g : Frame) (u : Space r) :
    (labels r).onLabel g (adjoint r u) = adjoint r ((labels r).onLabel g u) :=
  (canonical r).adjoint g u

end TensorWightman.QFT.TensorLabels
