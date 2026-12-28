module

public import TensorWightman.CountableSymmetry

@[expose] public section

/-!
# Diagonal cluster checks on one fixed lattice ray

Test one sequence for each list of components smeared with compact,
nonnegative normalized bumps. The limit for arbitrary pairs of joint
tests on every spacelike ray follows from locality and positive energy.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.ComponentData.Testing
open Profile Tube Reconstruction JointVacuum
open Fields (Index)
open TensorLabels (Space component labels)

variable {Tag : Type} {r : Tag → ℕ}

abbrev ListsOfBumps (r : Tag → ℕ) := List (Index r × ↥(Cluster.samples 0))

def unpack (p : ListsOfBumps r) : ComponentList r := p.map (fun t => (t.1,t.2.val))

def axis : H4 := WithLp.toLp 2 ![1,0,0,0]

lemma axis_spacelike : Last.square axis < 0 := by
  rw [Last.square,Last.magnitude]
  norm_num [axis]

def steps (n : ℕ) : H4 := (n : ℝ) • axis

lemma escapes : Cluster.Escapes atTop steps :=
  (spacelike_escapes axis_spacelike).comp tendsto_natCast_atTop_atTop

def diagonal (D : Kernels r) (p : ListsOfBumps r) : Prop :=
  Tendsto (fun n => coefficient D (unpack p) (unpack p) (steps n)) atTop
    (𝓝 (conj (read D (unpack p)) * read D (unpack p)))

lemma list_of_sample {l : Words (Space r)}
    (hl : Cluster.Sample (range component) (Cluster.samples 0) l) :
    ∃ p : ListsOfBumps r, liftList (unpack p) = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons a l ih =>
    obtain ⟨u,f⟩ := a
    obtain ⟨⟨i,hi⟩,hf⟩ := hl (u,f) (List.mem_cons_self)
    obtain ⟨p,hp⟩ := ih (fun _ he => hl _ (List.mem_cons_of_mem _ he))
    exact ⟨(i,⟨f,hf⟩)::p,congrArg₂ List.cons (Prod.ext hi rfl) hp⟩

variable (X : Data r)

lemma read_eq (l : ComponentList r) : X.distributions.words.W (liftList l) = read X.D l := by
  rw [lift_word,Distributions.on_product,Data.recovers]
  rfl

lemma coefficient_eq (l : ComponentList r) :
    X.distributions.words.coefficient (liftList l) (liftList l) = coefficient X.D l l := by
  funext x
  rw [coefficient,← read_eq X,lift_append,lift_adjoint,lift_shift]
  rfl

lemma diagonal_iff (p : ListsOfBumps r) :
    diagonal X.D p ↔
      Tendsto (fun n => X.distributions.words.coefficient (liftList (unpack p))
        (liftList (unpack p)) (steps n)) atTop
        (𝓝 (conj (X.distributions.words.W (liftList (unpack p))) *
          X.distributions.words.W (liftList (unpack p)))) := by
  simp only [diagonal,coefficient_eq,read_eq]

theorem diagonal_of_axioms (h : X.Axioms) (p : ListsOfBumps r) : diagonal X.D p := by
  apply (diagonal_iff X p).mpr
  let l := liftList (unpack p)
  have ht := (X.cluster_iff.mp h.cluster axis axis_spacelike (packet l).position
    (packet l).position).comp tendsto_natCast_atTop_atTop
  simpa only [Distributions.word_coefficient,Distributions.packet_value,comp_def,steps,l]
    using ht

theorem axioms_of_diagonal (hc : X.Covariant) (hl : X.Local) (hs : X.Spectrum)
    (hd : ∀ p, diagonal X.D p) : X.Axioms := by
  have hc' := X.distributions.covariant_words (X.covariant_iff.mp hc)
  have hl' := X.distributions.local_iff.mp (X.distributions.local_compact_iff.mp (X.local_iff.mp hl))
  have hs' : X.distributions.Spectrum :=
    fun i F hf hz => X.spectrum_iff.mp hs i F hf (fun p hp => hz p hp.2)
  apply X.word_iff.mpr
  apply ((Cluster.samples_determine 0).checks (TensorLabels.span r) hc' hl').mp
  intro l hp
  refine ⟨X.distributions.forward_words hs' l l,Or.inr ⟨steps,escapes,?_⟩⟩
  obtain ⟨p,rfl⟩ := list_of_sample hp
  exact (diagonal_iff X p).mp (hd p)

end TensorWightman.QFT.ComponentData.Testing
