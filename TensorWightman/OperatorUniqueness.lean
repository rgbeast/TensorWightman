module

public import TensorWightman.OperatorDistributions
public import TensorWightman.ClosedFields

@[expose] public section

/-!
# Unitary equivalence of component systems

The unitary is unique already from the vacuum and the component
operators on the polynomial domains. It automatically intertwines
the Poincaré action, spectral projections and the closed operators
obtained by closing the restrictions to those domains.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.OperatorTheory
open Profile Reconstruction JointVacuum
open TensorLabels (Space component labels)
open ComponentData (Kernels WightmanAxioms ComponentList liftList)
open Fields (Index)
open Corr (SpaceTest)

variable {Tag : Type} {r : Tag → ℕ} {D : Kernels r}
namespace System
variable (X Y : System r)

def core := Submodule.span ℂ (range X.ket)

lemma core_eq : X.core = X.model.fields.core :=
  extend_core X.Ω X.field

theorem core_le : X.core ≤ X.domain := by
  rw [X.core_eq]
  exact X.model.fields.core_le

theorem ket_mem (l : ComponentList r) : X.ket l ∈ X.core :=
  Submodule.subset_span ⟨l,rfl⟩

def restriction (i : Index r) (f : SpaceTest) : X.E →ₗ.[ℂ] X.E :=
  X.model.fields.coreOperator (component i) f

theorem closable (i : Index r) (f : SpaceTest) : (X.restriction i f).IsClosable :=
  X.model.fields.core_closable _ _

lemma restriction_graph (i : Index r) (f : SpaceTest) (u v : X.E) :
    (u,v) ∈ (X.restriction i f).graph ↔
      ∃ x : X.domain, (x : X.E) ∈ X.core ∧ (x : X.E) = u ∧ (X.field i f x : X.E) = v := by
  rw [LinearPMap.mem_graph_iff,X.core_eq]
  constructor
  · rintro ⟨x,rfl,rfl⟩
    refine ⟨X.model.fields.insert x,x.property,rfl,?_⟩
    rw [← X.basis]
    rfl
  · rintro ⟨x,hx,rfl,rfl⟩
    refine ⟨⟨x,hx⟩,rfl,?_⟩
    rw [← X.basis]
    rfl

/-- Neither system is required to start on the minimal domain. -/
structure Intertwines (U : X.E ≃ₗᵢ[ℂ] Y.E) : Prop where
  vacuum : U X.S.Ω = Y.S.Ω
  core : MapsTo U (X.core : Set X.E) Y.core
  field : ∀ i f (x : X.domain) (y : Y.domain), (x : X.E) ∈ X.core → U x = y →
    U (X.field i f x) = Y.field i f y

variable {X Y} {U V : X.E ≃ₗᵢ[ℂ] Y.E}

namespace Intertwines
variable (h : Intertwines X Y U)

include h in
theorem words (l : ComponentList r) : U (X.ket l) = Y.ket l := by
  induction l with
  | nil => exact h.vacuum
  | cons a l ih =>
    exact h.field a.1 a.2 (polynomial X.field X.Ω l) (polynomial Y.field Y.Ω l) (X.ket_mem l) ih

include h in
theorem unique (k : Intertwines X Y V) : U = V := by
  apply LinearIsometryEquiv.ext
  intro x
  have hs : (X.core : Set X.E) ⊆ {u | U u = V u} := by
    intro u hu
    refine TensorWightman.span_induction (p := fun v => U v = V v) hu ?_ ?_ ?_ ?_
    · rintro _ ⟨l,rfl⟩
      exact (h.words l).trans (k.words l).symm
    · simp
    · intro a b ha hb
      rw [map_add,map_add,ha,hb]
    · intro c a ha
      rw [map_smul,map_smul,ha]
  exact closure_minimal hs (isClosed_eq U.continuous V.continuous) (X.cyclic x)

include h in
theorem same : @System.kernels _ r X = @System.kernels _ r Y := by
  funext n i
  apply product_ext
  intro f
  rw [← X.matches_kernels.products,← Y.matches_kernels.products,expectation,expectation,
    ← h.vacuum,← h.words,U.inner_map_map]

end Intertwines

namespace Matches
variable (h : X.Matches D) (k : Y.Matches D)

def unitary (h : X.Matches D) (k : Y.Matches D) : X.E ≃ₗᵢ[ℂ] Y.E :=
  (h.represents.realizes h.axioms).unitary (k.represents.realizes h.axioms)

theorem intertwines : Intertwines X Y (h.unitary k) := by
  have hg := (h.represents.realizes h.axioms).intertwines (k.represents.realizes h.axioms)
  refine ⟨hg.vacuum,?_,?_⟩
  · rw [X.core_eq,Y.core_eq]
    exact hg.core
  intro i f x y hx he
  rw [X.core_eq] at hx
  have hy : (y : Y.E) ∈ Y.model.fields.core := he ▸ hg.core hx
  have hp := hg.field (component i) f ⟨x.val,hx⟩ ⟨y.val,hy⟩ he
  change h.unitary k (X.F (component i) f x : X.E) = (Y.F (component i) f y : Y.E) at hp
  rw [X.basis,Y.basis] at hp
  exact hp

include h k in
theorem uniqueness : ∃! U : X.E ≃ₗᵢ[ℂ] Y.E, Intertwines X Y U :=
  ⟨h.unitary k,h.intertwines k,fun _ hv => hv.unique (h.intertwines k)⟩

end Matches

theorem equivalent :
    @System.kernels _ r X = @System.kernels _ r Y ↔
      ∃! U : X.E ≃ₗᵢ[ℂ] Y.E, Intertwines X Y U := by
  constructor
  · intro he
    have hx := X.matches_kernels
    rw [he] at hx
    exact hx.uniqueness Y.matches_kernels
  · rintro ⟨_,h,_⟩
    exact h.same

namespace Intertwines
variable (h : Intertwines X Y U)

theorem target (h : Intertwines X Y U) : Y.Matches X.kernels := by
  rw [h.same]
  exact Y.matches_kernels

include h in
lemma canonical : U = X.matches_kernels.unitary h.target :=
  h.unique (X.matches_kernels.intertwines h.target)

include h in
theorem poincare (g : Frame) (x : X.E) : U (X.S.U g x) = Y.S.U g (U x) := by
  rw [h.canonical]
  exact (X.matches_kernels.represents.realizes X.axioms).unitary_poincare
    (h.target.represents.realizes X.axioms) g x

include h in
theorem projection {B : Set H4} (hb : MeasurableSet B) (x : X.E) :
    U (X.S.data.J.projection B x) = Y.S.data.J.projection B (U x) := by
  rw [h.canonical]
  exact (X.matches_kernels.represents.realizes X.axioms).unitary_projection
    (h.target.represents.realizes X.axioms) hb x

include h in
theorem closed_field (i : Index r) (f : SpaceTest) (x y : X.E) :
    (x,y) ∈ (X.restriction i f).closure.graph ↔
    (U x,U y) ∈ (Y.restriction i f).closure.graph := by
  rw [h.canonical]
  exact (X.matches_kernels.represents.realizes X.axioms).unitary_closed_field
    (h.target.represents.realizes X.axioms) (component i) f x y

include h in
theorem generator (v : H4) (x y : X.E) :
    (x,y) ∈ (X.S.data.generator v).graph ↔
    (U x,U y) ∈ (Y.S.data.generator v).graph := by
  rw [X.S.data.generator_graph,Y.S.data.generator_graph]
  change HasDerivAt (fun t : ℝ => X.S.U (Frame.move (t • v)) x) (Complex.I • y) 0 ↔
    HasDerivAt (fun t : ℝ => Y.S.U (Frame.move (t • v)) (U x)) (Complex.I • U y) 0
  constructor
  · intro ht
    let A := U.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
    have hd := A.hasFDerivAt.comp_hasDerivAt 0 ht
    change HasDerivAt (fun t : ℝ => U (X.S.U (Frame.move (t • v)) x)) (U (Complex.I • y)) 0 at hd
    simpa only [h.poincare,map_smul] using! hd
  intro ht
  let B := U.symm.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  have hd := B.hasFDerivAt.comp_hasDerivAt 0 ht
  change HasDerivAt (fun t : ℝ => U.symm (Y.S.U (Frame.move (t • v)) (U x)))
    (U.symm (Complex.I • U y)) 0 at hd
  simpa only [← h.poincare,map_smul,LinearIsometryEquiv.symm_apply_apply] using! hd

end Intertwines
end System

/-- Operator reconstruction on a minimal invariant domain and uniqueness
among all common-domain realizations of the same component correlations. -/
theorem reconstruction (h : WightmanAxioms D) :
    ∃ X : System r, X.Matches D ∧ @System.kernels _ r X = @D ∧ X.core = X.domain ∧
      ∀ Y : System r, Y.Matches D → ∃! U : X.E ≃ₗᵢ[ℂ] Y.E, X.Intertwines Y U := by
  have hm := onCore_matches h.represents
  refine ⟨reconstruct h,hm,hm.recovery,?_,fun _ => hm.uniqueness⟩
  change Submodule.span ℂ (range (onCore h.represents).ket) = h.reconstruct.fields.core
  change Submodule.span ℂ (range fun l =>
    (polynomial (h.reconstruct.fields.restricted ∘ component)
      ⟨_,h.reconstruct.fields.omega_core⟩ l : h.reconstruct.Space)) = _
  rw [component_core,← h.reconstruct.fields.core_span]

end TensorWightman.QFT.OperatorTheory
