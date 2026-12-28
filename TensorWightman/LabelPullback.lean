module

public import TensorWightman.Spectators

@[expose] public section

/-!
# Restricting to an arbitrary collection of tensor fields

A covariant family of Hermitian components in an existing theory determines
joint component distributions satisfying the tensor Wightman axioms.
The map from formal labels may have a kernel and need not be onto.
This allows both dependent components and restriction to a subsystem.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.TensorLabels
open Profile Reconstruction Wightman
open Fields (Index basis act)
open ComponentData (ComponentList)

variable {Tag : Type} {r : Tag → ℕ} {L : Type} [AddCommGroup L] [Module ℂ L]
variable {W : Functionals L} {R : Labels L}

/-- No spanning assumption on the collection is needed. -/
structure Multiplet (r : Tag → ℕ) (W : Functionals L) (R : Labels L) where
  C : Index r → L
  hermitian : ∀ i, W.A (C i) = C i
  law : ∀ a i, R.transform a (C i) = contract C (act (vector a) (basis i))

def Family.multiplet (P : Family r W.A R) : Multiplet r W R :=
  ⟨P.C,P.hermitian,P.law⟩

namespace Multiplet
variable (P : Multiplet r W R)

def map : Space r →ₗ[ℂ] L := Finsupp.linearCombination ℂ P.C

theorem map_component (i : Index r) : P.map (component i) = P.C i := by
  simp only [map,component,Finsupp.linearCombination_single,one_smul]

theorem map_adjoint (u : Space r) : P.map (adjoint r u) = W.A (P.map u) := by
  have hu : u ∈ Submodule.span ℂ (range (component (r := r))) := (span r).symm ▸ Submodule.mem_top
  refine TensorWightman.span_induction (p := fun v => P.map (adjoint r v) = W.A (P.map v))
    hu ?_ ?_ ?_ ?_
  · rintro _ ⟨i,rfl⟩
    rw [TensorLabels.hermitian,P.map_component,P.hermitian]
  · simp
  · intro x y hx hy
    simp only [map_add,hx,hy]
  · intro z x hx
    simp only [map_smulₛₗ,RingHom.id_apply,hx]

theorem map_transform (a : Last.Proper) (u : Space r) :
    P.map (transform r a u) = R.transform a (P.map u) := by
  have he : P.map.comp (transform r a) = (R.transform a).toLinearMap.comp P.map := by
    apply on_components
    intro i
    change P.map (transform r a (component i)) = R.transform a (P.map (component i))
    rw [transform_component,P.map_component,P.law]
    simp only [contract,map_sum,map_smul,P.map_component]
  exact DFunLike.congr_fun he u

def word (l : Words (Space r)) : Words L :=
  l.map fun p => (P.map p.1,p.2)

lemma word_append (l k : Words (Space r)) : P.word (l ++ k) = P.word l ++ P.word k :=
  List.map_append

lemma word_dagger (l : Words (Space r)) :
    P.word (dagger (adjoint r) l) = dagger W.A (P.word l) := by
  simp only [word,dagger,List.map_reverse,List.map_map,comp_def,P.map_adjoint]

lemma word_act (g : Frame) (l : Words (Space r)) :
    P.word ((labels r).act g l) = R.act g (P.word l) := by
  have he (u : Space r) : P.map ((labels r).onLabel g u) = R.onLabel g (P.map u) :=
    P.map_transform g.lin u
  simp only [word,Labels.act,List.map_map,comp_def,he]

lemma word_shift (x : H4) (l : Words (Space r)) :
    P.word (shiftWord x l) = shiftWord x (P.word l) := by
  rw [← (labels r).act_move,← R.act_move,P.word_act]

def pull : Functionals (Space r) where
  A := adjoint r
  involution := involutive r
  W := W.W ∘ P.word
  normalized := W.normalized
  positive := by
    simp only [comp_apply,P.word_append,P.word_dagger]
    exact W.positive.pull P.word
  slots := by
    intro l k
    obtain ⟨F,hF⟩ := W.slots (P.word l) (P.word k)
    refine ⟨F.comp P.map,fun i f => ?_⟩
    rw [comp_apply,P.word_append]
    exact hF (P.map i) f

theorem pull_coefficient (l k : Words (Space r)) :
    P.pull.coefficient l k = W.coefficient (P.word l) (P.word k) := by
  funext x
  change W.W (P.word (dagger (adjoint r) l ++ shiftWord x k)) = _
  rw [P.word_append,P.word_dagger,P.word_shift]
  rfl

theorem onto (hs : Submodule.span ℂ (range P.C) = ⊤) : Surjective P.map := by
  rw [← LinearMap.range_eq_top]
  apply top_unique
  rw [← hs]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact ⟨component i,P.map_component i⟩

theorem word_onto (hs : Submodule.span ℂ (range P.C) = ⊤) : Surjective P.word := by
  intro l
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons a l ih =>
    rcases a with ⟨i,f⟩
    obtain ⟨u,rfl⟩ := P.onto hs i
    obtain ⟨k,rfl⟩ := ih
    exact ⟨(u,f)::k,rfl⟩

theorem tests_iff (hs : Submodule.span ℂ (range P.C) = ⊤) (Q : (H4 → ℂ) → Prop) :
    (∀ l, Q (P.pull.coefficient l l)) ↔ ∀ l, Q (W.coefficient l l) := by
  simp only [P.pull_coefficient]
  constructor
  · intro h l
    obtain ⟨k,rfl⟩ := P.word_onto hs l
    exact h k
  · exact fun h l => h (P.word l)

theorem conditions (h : Conditions W R) : Conditions P.pull (labels r) where
  covariant := {
    adjoint := compatible
    invariant := by
      intro g l
      change W.W (P.word ((labels r).act g l)) = W.W (P.word l)
      rw [P.word_act,h.covariant.invariant] }
  locality := by
    intro i j f g hf hg hs l k
    change W.W (P.word (l ++ _)) = W.W (P.word (l ++ _))
    rw [P.word_append,P.word_append]
    exact h.locality (P.map i) (P.map j) f g hf hg hs (P.word l) (P.word k)
  forward := by
    intro l
    rw [P.pull_coefficient]
    exact h.forward _
  cluster := by
    obtain ⟨x,hx⟩ := h.cluster
    refine ⟨x,fun l k => ?_⟩
    rw [P.pull_coefficient]
    exact hx (P.word l) (P.word k)

def data (h : Conditions W R) : ComponentData.Data r :=
  ComponentData.fromWords rfl (P.conditions h)

theorem axioms (h : Conditions W R) : ComponentData.WightmanAxioms (P.data h).D :=
  (ComponentData.wightman_iff _).mpr (ComponentData.fromWords_axioms rfl (P.conditions h))

theorem recover_words (h : Conditions W R) :
    (P.data h).distributions.words = P.pull :=
  ComponentData.fromWords_eq rfl (P.conditions h)

theorem read (h : Conditions W R) (l : ComponentList r) :
    ComponentData.read (P.data h).D l = W.W (l.map fun z => (P.C z.1,z.2)) := by
  rw [← ComponentData.read_lift (P.axioms h)]
  change (P.data h).distributions.words.W (ComponentData.liftList l) = _
  rw [P.recover_words]
  change W.W (P.word (ComponentData.liftList l)) = _
  simp only [word,ComponentData.liftList,List.map_map,comp_def,P.map_component]

end Multiplet
end TensorWightman.QFT.TensorLabels
