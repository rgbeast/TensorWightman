module

public import TensorWightman.CanonicalTensors

@[expose] public section

/-!
# Extending distributions from component indices

At fixed arity only finitely many tuples occur for each input, even
when the species type is infinite. This includes arity zero and the
case of an empty species type.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.ComponentData
open Fields (Index)
open TensorLabels (Space component)

variable {I E : Type} {n : ℕ}

def tuple (u : Fin n → I →₀ ℂ) : (Fin n → I) →₀ ℂ :=
  Finsupp.ofSupportFinite (fun a => ∏ j, u j (a j)) (by
    classical
    apply (Fintype.piFinset (fun j => (u j).support)).finite_toSet.subset
    intro a ha
    refine Fintype.mem_piFinset.mpr (fun j => Finsupp.mem_support_iff.mpr ?_)
    intro hz
    exact ha (Finset.prod_eq_zero (Finset.mem_univ j) hz))

lemma tuple_update [DecidableEq (Fin n)] (u : Fin n → I →₀ ℂ) (j : Fin n)
    (v : I →₀ ℂ) (a : Fin n → I) :
    tuple (update u j v) a = v (a j) * ∏ k ∈ Finset.univ.erase j, u k (a k) := by
  change (∏ k, update u j v k (a k)) = _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),update_self]
  refine congrArg (v (a j) * ·) (Finset.prod_congr rfl (fun k hk => ?_))
  rw [update_of_ne (Finset.mem_erase.mp hk).1]

def tensor (I : Type) (n : ℕ) :
    MultilinearMap ℂ (fun _ : Fin n => I →₀ ℂ) ((Fin n → I) →₀ ℂ) where
  toFun := tuple
  map_update_add' := by
    intro _ u j v w
    ext1 a
    simp only [Finsupp.add_apply,tuple_update,add_mul]
  map_update_smul' := by
    intro _ u j z v
    ext1 a
    simp only [Finsupp.smul_apply,tuple_update,smul_eq_mul,mul_assoc]

lemma tensor_single (i : Fin n → I) :
    tensor I n (fun j => Finsupp.single (i j) 1) = Finsupp.single i 1 := by
  classical
  ext1 a
  change (∏ k, (Finsupp.single (i k) 1 : I →₀ ℂ) (a k)) = _
  by_cases he : i = a
  · subst a
    simp
  rw [Finsupp.single_eq_of_ne' he]
  obtain ⟨k,hk⟩ := Function.ne_iff.mp he
  exact Finset.prod_eq_zero (Finset.mem_univ k) (Finsupp.single_eq_of_ne' hk)

variable [AddCommMonoid E] [Module ℂ E]

/-- The unique multilinear extension, constructed by finite summation. -/
def extend (B : (Fin n → I) → E) :
    MultilinearMap ℂ (fun _ : Fin n => I →₀ ℂ) E :=
  (Finsupp.linearCombination ℂ B).compMultilinearMap (tensor I n)

lemma extend_single (B : (Fin n → I) → E) (i : Fin n → I) :
    extend B (fun j => Finsupp.single (i j) 1) = B i := by
  change Finsupp.linearCombination ℂ B (tensor I n _) = _
  rw [tensor_single,Finsupp.linearCombination_single,one_smul]

variable {Tag : Type} {r : Tag → ℕ}

lemma extend_component (B : (Fin n → Index r) → E) (i : Fin n → Index r) :
    extend B (component ∘ i) = B i := extend_single B i

/-- Induction in each slot. The other slots may already be arbitrary. -/
theorem all_labels {P : (Fin n → Space r) → Prop} (hb : ∀ i, P (component ∘ i))
    (hs : ∀ u j, (∀ i, P (update u j (component i))) → ∀ v, P (update u j v))
    (u : Fin n → Space r) : P u := by
  classical
  have main (s : Finset (Fin n)) :
      ∀ w : Fin n → Space r, (∀ j, j ∉ s → ∃ i, w j = component i) → P w := by
    induction s using Finset.induction_on with
    | empty =>
      intro w hw
      choose i hi using fun j => hw j (Finset.notMem_empty _)
      rw [show w = component ∘ i from funext hi]
      exact hb i
    | @insert j s _hj ih =>
      intro w hw
      rw [← update_eq_self j w]
      refine hs w j (fun i => ih _ (fun k hk => ?_)) _
      by_cases e : k = j
      · subst k
        exact ⟨i,update_self ..⟩
      rw [update_of_ne e]
      exact hw k (by simp [e,hk])
  exact main Finset.univ u (by simp)

variable {σ : ℂ →+* ℂ}

def Slots (σ : ℂ →+* ℂ) (B : (Fin n → Space r) → E) : Prop :=
  ∀ u j, ∃ T : Space r →ₛₗ[σ] E, ∀ v, B (update u j v) = T v

lemma multilinear_slots (B : MultilinearMap ℂ (fun _ : Fin n => Space r) E) :
    Slots (RingHom.id ℂ) B :=
  fun u j => ⟨B.toLinearMap u j, fun _ => rfl⟩

theorem Slots.ext {B D : (Fin n → Space r) → E} (hb : Slots σ B) (hd : Slots σ D)
    (h : ∀ i, B (component ∘ i) = D (component ∘ i)) (u) : B u = D u := by
  refine all_labels (P := fun v => B v = D v) h ?_ u
  intro w j hw v
  obtain ⟨b,eb⟩ := hb w j
  obtain ⟨d,ed⟩ := hd w j
  rw [eb,ed]
  have hv : v ∈ Submodule.span ℂ (range (component (r := r))) :=
    (TensorLabels.span r).symm ▸ Submodule.mem_top
  refine TensorWightman.span_induction (p := fun x => b x = d x) hv ?_ ?_ ?_ ?_
  · rintro _ ⟨i,rfl⟩
    rw [← eb,← ed,hw]
  · simp
  · intro x y hx hy
    rw [map_add,map_add,hx,hy]
  · intro z x hx
    rw [map_smulₛₗ,map_smulₛₗ,hx]

theorem extension_unique (B : (Fin n → Index r) → E) :
    ∃! D : MultilinearMap ℂ (fun _ : Fin n => Space r) E,
      ∀ i, D (component ∘ i) = B i :=
  ⟨extend B,extend_component B,fun D hd => MultilinearMap.ext
    ((multilinear_slots D).ext (multilinear_slots (extend B))
      (fun i => (hd i).trans (extend_component B i).symm))⟩

end TensorWightman.QFT.ComponentData
