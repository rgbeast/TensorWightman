module

public import TensorWightman.Spectators
public import TensorWightman.TranslationGenerators

@[expose] public section

/-!
# Exact tests for absence of spectrum

A joint spectral projection on an open set vanishes precisely when
all diagonal word distributions vanish there. Component labels suffice.
All statements hold in any field model representing the data.
-/

noncomputable section
open MeasureTheory Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Tube Reconstruction JointVacuum
open Last.Bochner

namespace Last.Data

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem zero_iff (d : Last.Data E) {S : Set H4} (hs : IsOpen S) (u : E) :
    SpectralZero (fun x => ⟪u,d.M.shift x u⟫_ℂ) S ↔ d.J.projection S u = 0 := by
  rw [(Last.Bochner.laws d.regular).canonical d.J d.spectralRepresentation hs.measurableSet]
  exact Cluster.absent hs d.regular u

end Last.Data

namespace JointVacuum.Model.Realizes
variable {L : Type} [AddCommGroup L] [Module ℂ L]
    {M : Model L} {D : Distributions L} {R : Labels L}

theorem projection_iff (h : M.Realizes D R) {S : Set H4} (hs : IsOpen S) :
    M.data.J.projection S = 0 ↔ ∀ l, SpectralZero (D.words.coefficient l l) S := by
  simp_rw [h.word_coefficient,M.data.zero_iff hs]
  exact ⟨fun hz _ => by rw [hz]; rfl,fun hp => h.cyclic.total.annihilates hp⟩

theorem sampled_projection_iff (h : M.Realizes D R) {S : Set H4} (hs : IsOpen S)
    {G : Set L} (hg : Submodule.span ℂ G = ⊤) {X : Set Corr.SpaceTest}
    (hx : Cluster.Determines X) :
    M.data.J.projection S = 0 ↔
      ∀ l, Cluster.Sample G X l → SpectralZero (D.words.coefficient l l) S :=
  (h.projection_iff hs).trans (hx.diagonal hg h.word_covariant hs).symm

end JointVacuum.Model.Realizes

namespace ComponentData
open TensorLabels (Space component)
variable {Tag : Type} {r : Tag → ℕ} {D : Kernels r} {M : Model (Space r)}

def adjointList (a : ComponentList r) : ComponentList r :=
  a.reverse.map (fun p => (p.1,Corr.adj p.2))

def coefficient (D : Kernels r) (a b : ComponentList r) (x : H4) :=
  read D (adjointList a ++ shiftWord x b)

lemma lift_adjoint (a : ComponentList r) :
    liftList (adjointList a) = dagger (TensorLabels.adjoint r) (liftList a) := by
  simp only [liftList,adjointList,dagger,← List.map_reverse,List.map_map,comp_def,
    TensorLabels.hermitian]

lemma lift_shift (x : H4) (a : ComponentList r) :
    liftList (shiftWord x a) = shiftWord x (liftList a) := by
  simp only [liftList,shiftWord,List.map_map,comp_def]

lemma coefficient_lift (h : WightmanAxioms D) (a b : ComponentList r) :
    h.data.distributions.words.coefficient (liftList a) (liftList b) = coefficient D a b := by
  funext x
  rw [coefficient,← read_lift h,lift_append,lift_adjoint,lift_shift]
  rfl

lemma of_sample {p : Words (Space r)}
    (hp : Cluster.Sample (range component) univ p) : ∃ a : ComponentList r, liftList a = p := by
  induction p with
  | nil => exact ⟨[],rfl⟩
  | cons x p ih =>
    obtain ⟨u,f⟩ := x
    obtain ⟨i,hi⟩ := (hp (u,f) (List.mem_cons_self)).1
    obtain ⟨a,ha⟩ := ih (fun _ he => hp _ (List.mem_cons_of_mem _ he))
    exact ⟨(i,f)::a,congrArg₂ List.cons (Prod.ext hi rfl) ha⟩

theorem Represents.projection_iff (h : Represents D M) {S : Set H4} (hs : IsOpen S) :
    M.data.J.projection S = 0 ↔ ∀ a, SpectralZero (coefficient D a a) S := by
  let k := h.realizes h.axioms
  constructor
  · intro he a
    rw [← coefficient_lift h.axioms]
    exact (k.projection_iff hs).mp he _
  intro he
  have hd : Cluster.Determines univ := fun _ ha f => ha f (mem_univ _)
  apply (k.sampled_projection_iff hs (TensorLabels.span r) hd).mpr
  intro p hp
  obtain ⟨a,rfl⟩ := of_sample hp
  rw [coefficient_lift h.axioms]
  exact he a

theorem Represents.mixed_spectral (h : Represents D M) {S : Set H4} (hs : MeasurableSet S)
    (hz : M.data.J.projection S = 0) (a b : ComponentList r) :
    SpectralZero (coefficient D a b) S := by
  rw [← coefficient_lift h.axioms,(h.realizes h.axioms).word_coefficient]
  have he := (Wightman.FieldsOn.null_projection M.data hs (M.ket (liftList a))).mpr
    (by rw [hz]; rfl)
  exact (M.data.laws.law _).mixed_zero he _

end ComponentData
end TensorWightman.QFT
