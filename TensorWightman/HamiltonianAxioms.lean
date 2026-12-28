module

public import TensorWightman.PositiveSpectrum

@[expose] public section

/-!
# Choosing the operator spectrum axiom

Start with a strongly continuous Poincaré action and a vacuum. The
Hamiltonian is defined before imposing any positivity. Nonnegativity
in the single time direction, checked on the derivative domain, is
equivalent to the joint support axiom for this action. The constructors
below also accept an independently specified time generator.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.OperatorTheory
open Profile Reconstruction Last Last.Bochner

namespace VacuumAction
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (A : VacuumAction E)

def time (t : ℝ) := A.U (Frame.move (pos (t,0)))

def line : UnitaryLine E where
  U := A.time
  zero u := by
    change A.motion.shift (pos (0,0)) u = _
    rw [show ((0,0) : Four) = 0 from rfl,map_zero,A.motion.shift_zero]
  add s t u := by
    change A.motion.shift (pos (s+t,0)) u =
      A.motion.shift (pos (s,0)) (A.motion.shift (pos (t,0)) u)
    rw [show ((s+t,0) : Four) = (s,0) + (t,0) by simp,map_add,A.motion.shift_add]
  isometry t x y := (A.unitary _).inner_map_map x y
  continuous u := (A.regular u).comp (show Continuous (fun t : ℝ => pos (t,0)) by fun_prop)

def hamiltonian := A.line.generator

def Generates (H : E →ₗ.[ℂ] E) : Prop :=
  ∀ u y, (u,y) ∈ H.graph ↔ HasDerivAt (fun t => A.time t u) (Complex.I • y) 0

theorem generates : A.Generates A.hamiltonian := A.line.graph_iff

theorem generator_unique {H : E →ₗ.[ℂ] E} (hg : A.Generates H) : H = A.hamiltonian := by
  apply le_antisymm <;> apply LinearPMap.le_of_le_graph
  · rintro ⟨u,y⟩ h
    exact (A.generates u y).mpr ((hg u y).mp h)
  rintro ⟨u,y⟩ h
  exact (hg u y).mpr ((A.generates u y).mp h)

def Spectrum : Prop :=
  ∀ v, SpectralZero (fun x => ⟪v,A.U (Frame.move x) v⟫_ℂ) futureSetᶜ

def Positive : Prop :=
  ∀ u y, (u,y) ∈ A.hamiltonian.graph → 0 ≤ (⟪u,y⟫_ℂ).re

variable [CompleteSpace E]

theorem self_adjoint : IsSelfAdjoint A.hamiltonian := A.line.self_adjoint

theorem spectrum_iff : A.Spectrum ↔ A.Positive := by
  unfold Positive
  simp_rw [A.generates _ _]
  exact Motion.spectrum_iff A.regular

theorem spectrum_of_generator {H : E →ₗ.[ℂ] E} (hg : A.Generates H)
    (hp : ∀ u y, (u,y) ∈ H.graph → 0 ≤ (⟪u,y⟫_ℂ).re) : A.Spectrum := by
  rw [A.generator_unique hg] at hp
  exact A.spectrum_iff.mpr hp

def ofPositive (hp : A.Positive) : Symmetry E :=
  ⟨A,A.spectrum_iff.mpr hp⟩

def ofGenerator (H : E →ₗ.[ℂ] E) (hg : A.Generates H)
    (hp : ∀ u y, (u,y) ∈ H.graph → 0 ≤ (⟪u,y⟫_ℂ).re) : Symmetry E :=
  ⟨A,A.spectrum_of_generator hg hp⟩

theorem same_generator (H : E →ₗ.[ℂ] E) (hg : A.Generates H)
    (hp : ∀ u y, (u,y) ∈ H.graph → 0 ≤ (⟪u,y⟫_ℂ).re) :
    (A.ofGenerator H hg hp).data.hamiltonian = H :=
  ((A.ofGenerator H hg hp).data.generator_unique hg).symm

end VacuumAction

end TensorWightman.QFT.OperatorTheory
