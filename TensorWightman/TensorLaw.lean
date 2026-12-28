module

public import TensorWightman.VectorAction

@[expose] public section

/-!
# Tensor multiplets of arbitrary finite ranks

The transformation law is the ordinary tensor power of the Lorentz
matrix for each species. Linear relations between components are
permitted. The law implies regularity, adjoint covariance and the
boost identity required for the Euclidean construction.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.TensorLabels
open Profile Reconstruction Wightman
open Fields (Index Args basis weight act realBoost)

variable {Tag : Type} {r : Tag → ℕ} {L : Type} [AddCommGroup L] [Module ℂ L]

def coefficient (i : Index r) (j : Fin (r i.1) → Fin 4) (a : Last.Proper) : ℂ :=
  weight (act (vector a) (basis i)) j

lemma coefficient_real (i : Index r) (j : Fin (r i.1) → Fin 4) (a : Last.Proper) :
    conj (coefficient i j a) = coefficient i j a := by
  change conj (∏ k, vector a (Fields.unitVec (i.2 k)) (j k)) = _
  rw [map_prod]
  simp only [column_real]
  rfl

lemma coefficient_continuous (i : Index r) (j : Fin (r i.1) → Fin 4) :
    Continuous (coefficient i j) :=
  continuous_finsetProd Finset.univ (fun k _ => vector_continuous (Fields.unitVec (i.2 k)) (j k))

/-- The transformation on basis labels implies the law on all
factorized polarizations by multilinearity. -/
lemma transform_contract (C : Index r → L) (a : Last.Proper) (T : L →ₗ[ℂ] L)
    (h : ∀ i, T (C i) = contract C (act (vector a) (basis i))) (u : Args r) :
    T (contract C u) = contract C (act (vector a) u) := by
  rw [contract,map_sum]
  simp only [map_smul,h,contract,Finset.smul_sum,smul_smul]
  change (∑ x : Fin (r u.1) → Fin 4, ∑ b : Fin (r u.1) → Fin 4,
    (weight u x * weight (act (vector a) (basis (r := r) ⟨u.1,x⟩)) b) • C ⟨u.1,b⟩) =
    ∑ b : Fin (r u.1) → Fin 4, weight (act (vector a) u) b • C ⟨u.1,b⟩
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Fields.expand_weight (linear_action a) u b,Finset.sum_smul]

/-- A real tensor multiplet with possibly dependent components. -/
structure Family (r : Tag → ℕ) (A : L →ₛₗ[starRingEnd ℂ] L) (R : Labels L) where
  C : Index r → L
  hermitian : ∀ i, A (C i) = C i
  span : Submodule.span ℂ (range C) = ⊤
  law : ∀ a i, R.transform a (C i) = contract C (act (vector a) (basis i))

namespace Family
variable {A : L →ₛₗ[starRingEnd ℂ] L} {R : Labels L} (P : Family r A R)

def expansion (i : Index r) : R.Expansion (P.C i) where
  I := Fin (r i.1) → Fin 4
  v := fun j => P.C ⟨i.1,j⟩
  c := coefficient i
  continuous := coefficient_continuous i
  expand := fun a => P.law a i

include P in
theorem regular : R.Regular := R.regular_of_span P.C P.span P.expansion

include P in
lemma adjoint (g : Frame) (u : L) : R.onLabel g (A u) = A (R.onLabel g u) := by
  have hu : u ∈ Submodule.span ℂ (range P.C) := P.span.symm ▸ Submodule.mem_top
  refine TensorWightman.span_induction
    (p := fun v => R.onLabel g (A v) = A (R.onLabel g v)) hu ?_ ?_ ?_ ?_
  · rintro _ ⟨i,rfl⟩
    rw [P.hermitian,Labels.onLabel,P.law]
    change (∑ j, coefficient i j g.lin • P.C ⟨i.1,j⟩) =
      A (∑ j, coefficient i j g.lin • P.C ⟨i.1,j⟩)
    rw [map_sum]
    simp only [map_smulₛₗ,P.hermitian,coefficient_real]
  · simp
  · intro x y hx hy
    simp only [map_add,hx,hy]
  · intro z x hx
    simp only [map_smulₛₗ,RingHom.id_apply,hx]

theorem polarized (a : Last.Proper) (u : Args r) :
    R.transform a (contract P.C u) = contract P.C (act (vector a) u) :=
  transform_contract P.C a (R.transform a).toLinearMap (P.law a) u

def components {W : Functionals L} (Q : Family r W.A R) : Components W R r where
  C := Q.C
  hermitian := Q.hermitian
  span := Q.span
  boosts := by
    intro d t i
    rw [Labels.onLabel,Q.law,vector_boost]
    rfl

end Family
end TensorWightman.QFT.TensorLabels
