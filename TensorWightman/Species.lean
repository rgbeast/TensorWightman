module

public import TensorWightman.SpectralTests
public import TensorWightman.ScalarComparison

/-!
# Finite selection of species and the axioms

Forgetting species, allowing repetitions, preserves the full distributional
axioms. Conversely, for a given family of tempered kernels, the assumptions are
local in the finite set of species, with all arities retained. The final results
compare spectral projections in the cyclic representations of the restricted
systems with the joint spectral projections of the original theory.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Function Topology
open scoped Real InnerProductSpace ComplexConjugate
open TensorWightman TensorWightman.QFT
open TensorWightman.QFT.Reconstruction TensorWightman.QFT.JointVacuum
open TensorWightman.QFT.ComponentData
open TensorWightman.QFT.Fields (Index)
namespace TensorWightman.QFT.Species

variable {S U : Type} {r : S → ℕ} {D : Kernels r} {n m : ℕ}

def index (f : U → S) (i : Index (r ∘ f)) : Index r := ⟨f i.1,i.2⟩

def select (D : Kernels r) (f : U → S) : Kernels (r ∘ f) :=
  fun {_} i => D (index f ∘ i)

def packet (f : U → S) (a : TestPacket (r ∘ f)) : TestPacket r :=
  ⟨a.size,index f ∘ a.labels,a.test⟩

theorem append {X Y : Type} (f : X → Y) (x : Fin n → X) (y : Fin m → X) :
    f ∘ Fin.append x y = Fin.append (f ∘ x) (f ∘ y) := by
  funext i
  refine Fin.addCases (motive := fun i =>
    (f ∘ Fin.append x y) i = Fin.append (f ∘ x) (f ∘ y) i) ?_ ?_ i
  · intro j
    simp
  · intro j
    simp

theorem pair (D : Kernels r) (f : U → S) (a b : TestPacket (r ∘ f)) :
    ordered (select D f) (packetStar a) b =
      ordered D (packetStar (packet f a)) (packet f b) := by
  simp only [ordered,select,append]
  rfl

/-- The new family is a subsystem even if the species map repeats labels. -/
theorem pullback (h : WightmanAxioms D) (f : U → S) :
    WightmanAxioms (select D f) where
  normalized i := h.normalized _
  positivity := by
    intro α s a c
    simp only [pair]
    exact h.positivity s (packet f ∘ a) c
  covariance := by
    intro n g i F
    exact h.covariance g (index f ∘ i) F
  locality := by
    intro n i k F hf hs
    exact h.locality (index f ∘ i) k F hf hs
  spectrum i := h.spectrum (index f ∘ i)
  cluster := by
    intro v hv n m i j F G
    simp only [select,append]
    exact h.cluster v hv (index f ∘ i) (index f ∘ j) F G

theorem read_select (D : Kernels r) (f : U → S) (l : ComponentList (r ∘ f)) :
    read (select D f) l = read D (l.map fun p => (index f p.1,p.2)) := by
  let F := fun p : Index (r ∘ f) × Corr.SpaceTest => (index f p.1,p.2)
  let m := l.map F
  suffices ∀ (n : ℕ) (g : Fin n → Index r × Corr.SpaceTest),
      List.ofFn g = m → read (select D f) l = D (fun i => (g i).1) (product fun i => (g i).2) by
    exact this m.length m.get (List.ofFn_get m)
  intro n g hg
  have len : n = l.length := by simpa [m] using congrArg List.length hg
  subst n
  have he : g = F ∘ l.get := by
    apply List.ofFn_injective
    rw [hg,← List.map_ofFn,List.ofFn_get]
  rw [he]
  rfl

/-- There is no common finite bound on the number of different species
in a positive matrix. Use one finite subfamily for the entire matrix. -/
def FiniteSelections (D : Kernels r) : Prop :=
  ∀ s : Finset S, WightmanAxioms (select D (Subtype.val : s → S))

theorem FiniteSelections.positivity (h : FiniteSelections D) :
    MatrixPositive (fun a b => ordered D (packetStar a) b) := by
  classical
  intro α s a c
  let F : Finset S := s.biUnion fun x => Finset.univ.image fun i => ((a x).labels i).1
  let f := (Subtype.val : F → S)
  have mem (x : α) (hx : x ∈ s) (i : Fin (a x).size) : ((a x).labels i).1 ∈ F :=
    Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  let b : α → TestPacket (r ∘ f) := fun x =>
    if hx : x ∈ s then
      ⟨(a x).size,fun i => ⟨⟨((a x).labels i).1,mem x hx i⟩,((a x).labels i).2⟩,(a x).test⟩
    else ComponentData.vacuum _
  have eq (x : α) (hx : x ∈ s) : packet f (b x) = a x := by
    dsimp only [b]
    rw [dite_eq_left hx]
    rfl
  obtain ⟨v,hv,he⟩ := (h F).positivity s b c
  refine ⟨v,hv,Eq.trans ?_ he⟩
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  apply congrArg (fun z : ℂ => conj (c x) * c y * z)
  exact ((pair D f (b x) (b y)).trans (by rw [eq x hx,eq y hy])).symm

theorem finite_iff (D : Kernels r) : WightmanAxioms D ↔ FiniteSelections D := by
  classical
  refine ⟨fun h s => pullback h _,fun h => ?_⟩
  let occurs {n : ℕ} (i : Fin n → Index r) := Finset.univ.image fun k => (i k).1
  have inc {n : ℕ} (i : Fin n → Index r) (k : Fin n) : (i k).1 ∈ occurs i :=
    Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩
  refine ⟨?_,h.positivity,?_,?_,?_,?_⟩
  · intro i
    exact (h (occurs i)).normalized (fun k => ⟨⟨(i k).1,inc i k⟩,(i k).2⟩)
  · intro n g i F
    exact (h (occurs i)).covariance g (fun k => ⟨⟨(i k).1,inc i k⟩,(i k).2⟩) F
  · intro n i j F hf hs
    exact (h (occurs i)).locality (fun k => ⟨⟨(i k).1,inc i k⟩,(i k).2⟩) j F hf hs
  · intro n i
    exact (h (occurs i)).spectrum (fun k => ⟨⟨(i k).1,inc i k⟩,(i k).2⟩)
  · intro v hv n m i j F G
    let K := occurs i ∪ occurs j
    let f := (Subtype.val : K → S)
    let a : Fin n → Index (r ∘ f) :=
      fun k => ⟨⟨(i k).1,Finset.mem_union_left _ (inc i k)⟩,(i k).2⟩
    let b : Fin m → Index (r ∘ f) :=
      fun k => ⟨⟨(j k).1,Finset.mem_union_right _ (inc j k)⟩,(j k).2⟩
    have z := (h K).cluster v hv a b F G
    simp only [select,append] at z
    exact z

section Projection
open _root_.TensorWightman.QFT.TensorLabels (Space)
variable {M : Model (Space r)} {V : Set H4}

def words (f : U → S) (l : ComponentList (r ∘ f)) : ComponentList r :=
  l.map fun p => (index f p.1,p.2)

theorem coefficient_select (D : Kernels r) (f : U → S) (a b : ComponentList (r ∘ f)) :
    ComponentData.coefficient (select D f) a b =
      ComponentData.coefficient D (words f a) (words f b) := by
  funext x
  rw [ComponentData.coefficient,read_select,ComponentData.coefficient]
  simp only [words,adjointList,shiftWord,List.map_append,← List.map_reverse,
    List.map_map,comp_def]

/-- A projection is zero if it kills the component words. Equivalently,
all their scalar spectral measures vanish on the given Borel set. -/
theorem diagonal_test (h : Represents D M) (hv : MeasurableSet V) :
    M.data.J.projection V = 0 ↔
    ∀ a : ComponentList r, M.data.J.diagonal (M.ket (liftList a)) V = 0 := by
  simp_rw [Wightman.FieldsOn.null_projection M.data hv]
  constructor
  · intro he a
    rw [he]
    rfl
  intro he
  have hd : Cluster.Determines univ := fun _ ha f => ha f (mem_univ _)
  apply hd.annihilates (h.realizes h.axioms).cyclic (TensorLabels.span r)
  intro p hp
  obtain ⟨a,rfl⟩ := of_sample hp
  exact he a

/-- Relabeling a word preserves its entire diagonal measure, including
any atoms or singular part. The two representations can be different. -/
theorem diagonal_select (f : U → S) (h : Represents D M)
    {N : Model (Space (r ∘ f))} (k : Represents (select D f) N)
    (a : ComponentList (r ∘ f)) :
    N.data.J.diagonal (N.ket (liftList a)) =
      M.data.J.diagonal (M.ket (liftList (words f a))) := by
  have hc := coefficient_select D f a a
  rw [← coefficient_lift k.axioms,← coefficient_lift h.axioms,
    (k.realizes k.axioms).word_coefficient,(h.realizes h.axioms).word_coefficient] at hc
  apply Last.wave_unique
  intro x
  rw [N.data.spectralRepresentation,M.data.spectralRepresentation]
  exact congrFun hc x

theorem subsystem_zero (f : U → S) (h : Represents D M)
    {N : Model (Space (r ∘ f))} (k : Represents (select D f) N)
    (hv : MeasurableSet V) (hz : M.data.J.projection V = 0) :
    N.data.J.projection V = 0 := by
  apply (diagonal_test k hv).mpr
  intro a
  rw [diagonal_select f h k]
  exact (diagonal_test h hv).mp hz (words f a)

def admissible (A : Finset S) (l : ComponentList r) : Prop :=
  ∀ p ∈ l, p.1.1 ∈ A

lemma lift (A : Finset S) (l : ComponentList r) (hl : admissible A l) :
    ∃ b : ComponentList (r ∘ (Subtype.val : A → S)), words Subtype.val b = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons p l ih =>
    obtain ⟨b,hb⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    refine ⟨(⟨⟨p.1.1,hl p List.mem_cons_self⟩,p.1.2⟩,p.2)::b,?_⟩
    change p :: words (Subtype.val : A → S) b = p::l
    rw [hb]

/-- A Borel set is null for the global representation exactly when it is
null for the cyclic representations of all finite subfamilies. -/
theorem null_iff (h : Represents D M) (ho : MeasurableSet V) :
    M.data.J.projection V = 0 ↔
      ∀ A : Finset S, (pullback h.axioms (Subtype.val : A → S)).reconstruct.data.J.projection V = 0 := by
  classical
  constructor
  · intro hz A
    exact subsystem_zero _ h (pullback h.axioms _).represents ho hz
  intro hz
  apply (diagonal_test h ho).mpr
  intro l
  let A := (l.map fun p => p.1.1).toFinset
  have ha : admissible A l := by
    intro p hp
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,hp,rfl⟩)
  obtain ⟨b,hb⟩ := lift A l ha
  let k := (pullback h.axioms (Subtype.val : A → S)).represents
  rw [← hb,← diagonal_select _ h k]
  exact (diagonal_test k ho).mp (hz A) b

end Projection

end TensorWightman.QFT.Species
