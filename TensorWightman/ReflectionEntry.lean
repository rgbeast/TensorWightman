module

public import TensorWightman.GramLimits

@[expose] public section

/-!
# Component formula for reflection entries

The order on the left is reversed, and each temporal tensor index on
that side contributes a conjugated Wick factor. The product is nonzero
and independent of the distributions. There is no field realization in
the component formula.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Tube Multi JointVacuum EuclideanStates
open Lists (Cut)
open Fields (Index Args basis wick)
open TensorLabels (Space component adjoint)
open Wightman (contract)
open Wightman.Multiplet renaming phase → wickPhase
open Wightman.Multiplet (phase_ne wick_weight reflected)

variable {n m l : ℕ}

namespace Lists.Cut

lemma join_onto {X : Type} (C : Cut n m l) (p : Fin l → X) :
    ∃ i j, C.join i j = p := by
  induction C with
  | start _ => exact ⟨Fin.elim0,p,rfl⟩
  | step D ih =>
    obtain ⟨i,j,hj⟩ := ih p
    refine ⟨Fin.cons (j 0) i,Fin.tail j,?_⟩
    rw [join,Fin.tail_cons,Fin.cons_zero,Fin.cons_self_tail,hj]

lemma join_map₂ {X Y Z : Type} (D : Cut n m l) (f : X → Y → Z)
    (a : Fin n → X) (b : Fin m → X) (u : Fin n → Y) (v : Fin m → Y) :
    D.join (fun k => f (a k) (u k)) (fun k => f (b k) (v k)) =
    fun k => f (D.join a b k) (D.join u v k) := by
  let x := fun k => (a k,u k)
  let y := fun k => (b k,v k)
  rw [show D.join a b = Prod.fst ∘ D.join x y from (D.join_map Prod.fst x y).symm,
    show D.join u v = Prod.snd ∘ D.join x y from (D.join_map Prod.snd x y).symm]
  exact (D.join_map (uncurry f) x y).symm

lemma prod_join {X : Type} [CommMonoid X] (D : Cut n m l)
    (a : Fin n → X) (b : Fin m → X) :
    ∏ k, D.join a b k = (∏ k, a k) * ∏ k, b k := by
  induction D with
  | start _ => simp [join]
  | step C ih =>
    rw [join,ih,Fin.prod_univ_succ (Fin.cons (a 0) b),Fin.prod_univ_succ a]
    simp only [Fin.cons_zero,Fin.cons_succ,Fin.tail]
    ac_rfl

end Lists.Cut

namespace ComponentData

variable {Tag : Type} {r : Tag → ℕ} {D : Kernels r} {V : Windows (Index r)}

lemma wick_basis_component (i : Index r) :
    contract component (wick (basis i)) = wickPhase i • component i := by
  rw [contract]
  change (∑ k : Fin (r i.1) → Fin 4,
    Fields.weight (wick (basis i)) k • component (r := r) ⟨i.1,k⟩) = _
  rw [Finset.sum_eq_single i.2]
  · erw [wick_weight (basis i) i.2,Fields.basis_weight i i.2,ite_eq_left rfl,mul_one]
    rfl
  · intro b _ hb
    erw [wick_weight (basis i) b,Fields.basis_weight i b,ite_eq_right (Ne.symm hb),mul_zero,zero_smul]
  · simp

lemma adjoint_contract (u : Args r) :
    adjoint r (contract component u) = contract component (Fields.adj u) := by
  simp only [contract,map_sum,map_smulₛₗ,TensorLabels.hermitian]
  change (∑ k : Fin (r u.1) → Fin 4, conj (Fields.weight u k) •
      component (r := r) ⟨u.1,k⟩) =
    ∑ k : Fin (r u.1) → Fin 4, Fields.weight (Fields.adj u) k • component (r := r) ⟨u.1,k⟩
  simp [Fields.weight,Fields.adj,Fields.act,Pol.adj,map_prod]
  rfl

lemma reflected_component (i : Index r) :
    contract component (wick (Fields.T (Fields.adj (basis i)))) =
      conj (wickPhase i) • component i := by
  rw [← (Fields.reflected alongX (basis i)).1,← adjoint_contract,wick_basis_component,
    map_smulₛₗ,TensorLabels.hermitian]

lemma reflected_labels (C : Cut n m l) (i : Fin n → Index r) (j : Fin m → Index r) :
    wickLabels (reflected C (basis ∘ i) (basis ∘ j)) =
      fun k => C.join (conj ∘ wickPhase ∘ i) (wickPhase ∘ j) k • (component ∘ C.join i j) k := by
  let f := fun u : Args r => contract component (wick u)
  change f ∘ C.join (Fields.T ∘ Fields.adj ∘ (basis ∘ i)) (basis ∘ j) = _
  rw [C.join_map]
  simp only [f,comp_def,reflected_component,wick_basis_component]
  exact C.join_map₂ (fun z b => z • component b) (conj ∘ wickPhase ∘ i) (wickPhase ∘ j) i j

/-- The left phase is complex conjugated. -/
def reflectionPhase (i : Fin n → Index r) (j : Fin m → Index r) :=
  (∏ k, conj (wickPhase (i k))) * ∏ k, wickPhase (j k)

lemma reflectionPhase_ne (i : Fin n → Index r) (j : Fin m → Index r) :
    reflectionPhase i j ≠ 0 :=
  mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ => by
    simpa using! phase_ne (i k))
    (Finset.prod_ne_zero_iff.mpr fun _ _ => phase_ne _)

theorem reflected_laplace (D : Kernels r) (C : Cut n m l)
    (i : Fin n → Index r) (j : Fin m → Index r) (y : Points l) :
    laplace D (reflected C (basis ∘ i) (basis ∘ j)) y =
      reflectionPhase i j * D (C.join i j) (laplaceTest y) := by
  let T := extend (fun q : Fin l → Index r => D q)
  have hb : T (component ∘ C.join i j) = D (C.join i j) := extend_component _ _
  rw [laplace,reflected_labels]
  change T (fun k => C.join (conj ∘ wickPhase ∘ i) (wickPhase ∘ j) k •
    (component ∘ C.join i j) k) _ = _
  rw [T.map_smul_univ,hb,smul_apply,smul_eq_mul,C.prod_join]
  rfl

/-- An entry as a linear expression in joint distributions, defined
even if no cyclic realization is known. -/
def reflectionEntry (D : Kernels r) (s t : Sample V) :=
  laplace D (reflected (Cut.atLength s.1 t.1) (basis ∘ s.2.1) (basis ∘ t.2.1))
    ((Cut.atLength s.1 t.1).fuse (delta s.1 (embed s.2.2.val)) (delta t.1 (embed t.2.2.val)))

theorem WightmanAxioms.reflectionEntry_eq (h : WightmanAxioms D) (s t : Sample V) :
    reflectionEntry D s t = (h.sampled V).gram s t :=
  (h.gram_laplace s t).symm

theorem reflectionEntry_eq (D : Kernels r) (s t : Sample V) :
    reflectionEntry D s t = reflectionPhase s.2.1 t.2.1 *
      D ((Cut.atLength s.1 t.1).join s.2.1 t.2.1)
        (laplaceTest ((Cut.atLength s.1 t.1).fuse
          (delta s.1 (embed s.2.2.val)) (delta t.1 (embed t.2.2.val)))) :=
  reflected_laplace D _ _ _ _

end ComponentData
end TensorWightman.QFT
