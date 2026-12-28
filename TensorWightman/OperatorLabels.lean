module

public import TensorWightman.Spectators

@[expose] public section

/-!
# Component operators and their common polynomial domain

Taking the cyclic span over component indices gives the same algebraic
subspace as taking it over all formal label combinations. This argument
needs no topology, positivity or independence of the operators.
-/

noncomputable section
open Function Set
namespace TensorWightman.QFT.OperatorTheory
open Profile Reconstruction ComponentData
open Corr (SpaceTest)
open TensorLabels (Space component)
open Fields (Index)

variable {Tag : Type} {r : Tag → ℕ} {E : Type} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {D : Submodule ℂ E}

abbrev Operators (r : Tag → ℕ) (D : Submodule ℂ E) :=
  Index r → SpaceTest →ₗ[ℂ] D →ₗ[ℂ] D

def polynomial (A : Operators r D) (v : D) : ComponentList r → D
  | [] => v
  | (i,f)::l => A i f (polynomial A v l)

def extend (A : Operators r D) : Space r →ₗ[ℂ] SpaceTest →ₗ[ℂ] D →ₗ[ℂ] D :=
  Finsupp.linearCombination ℂ A

lemma component_apply (A : Operators r D) (i : Index r) : extend A (component i) = A i := by
  simp only [extend,component,Finsupp.linearCombination_single,one_smul]

variable (F : Space r →ₗ[ℂ] SpaceTest →ₗ[ℂ] D →ₗ[ℂ] D) (v : D)

lemma extend_restrict : extend (F ∘ component) = F := by
  exact TensorLabels.on_components (L := SpaceTest →ₗ[ℂ] D →ₗ[ℂ] D) (r := r) (f := extend (F ∘ component)) (g := F)
    (component_apply (F ∘ component))

lemma lift_polynomial (l : ComponentList r) :
    Wightman.word F v (liftList l) = polynomial (F ∘ component) v l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨i,f⟩
    change F (component i) f (Wightman.word F v (liftList l)) = F (component i) f _
    rw [ih]

lemma extend_polynomial (A : Operators r D) (l : ComponentList r) :
    Wightman.word (extend A) v (liftList l) = polynomial A v l := by
  rw [lift_polynomial,show extend A ∘ component = A from funext (component_apply A)]

def generated (A : Operators r D) (v : D) := Submodule.span ℂ (range (polynomial A v))

theorem on_generated (A : Operators r D) (v : D) (i : Index r) (f : SpaceTest)
    (u : D) (hu : u ∈ generated A v) : A i f u ∈ generated A v := by
  refine TensorWightman.span_induction (p := fun y => A i f y ∈ generated A v)
    hu ?_ ?_ ?_ ?_
  · rintro _ ⟨l,rfl⟩
    exact Submodule.subset_span ⟨(i,f)::l,rfl⟩
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro c x hx
    rw [map_smul]
    exact Submodule.smul_mem _ _ hx

theorem on_span (i : Space r) (f : SpaceTest) {u : D}
    (hu : u ∈ generated (F ∘ component) v) : F i f u ∈ generated (F ∘ component) v := by
  have hi : i ∈ Submodule.span ℂ (range (component (r := r))) :=
    (TensorLabels.span r).symm ▸ Submodule.mem_top
  refine TensorWightman.span_induction (p := fun x => F x f u ∈ generated (F ∘ component) v)
    hi ?_ ?_ ?_ ?_
  · rintro _ ⟨j,rfl⟩
    exact on_generated _ _ j f _ hu
  · simp
  · intro x y hx hy
    simp only [map_add,LinearMap.add_apply]
    exact Submodule.add_mem _ hx hy
  · intro c x hx
    simp only [map_smul,LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ hx

lemma word_mem (l : Words (Space r)) :
    Wightman.word F v l ∈ generated (F ∘ component) v := by
  induction l with
  | nil => exact Submodule.subset_span ⟨[],rfl⟩
  | cons x l ih => exact on_span F v x.1 x.2 ih

theorem component_core :
    Submodule.span ℂ (range fun l => (polynomial (F ∘ component) v l : E)) =
      Submodule.span ℂ (range fun l => (Wightman.word F v l : E)) := by
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨l,rfl⟩
    exact ⟨liftList l,congrArg Subtype.val (lift_polynomial F v l)⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    have hm : D.subtype (Wightman.word F v l) ∈ (generated (F ∘ component) v).map D.subtype :=
      Submodule.mem_map_of_mem (word_mem F v l)
    rw [generated,Submodule.map_span,← range_comp] at hm
    exact hm

theorem extend_core (A : Operators r D) :
    Submodule.span ℂ (range fun l => (polynomial A v l : E)) =
      Submodule.span ℂ (range fun l => (Wightman.word (extend A) v l : E)) := by
  rw [← component_core,show extend A ∘ component = A from funext (component_apply A)]

end TensorWightman.QFT.OperatorTheory
