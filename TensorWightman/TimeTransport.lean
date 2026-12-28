module

public import TensorWightman.HeatRegularity

@[expose] public section

/-!
# Transporting a Hilbert space realization

The pairs of a core transport to the whole graph after taking their
closed span. For the time-translation line we transport both the
self-adjoint generator and the right derivative of imaginary time.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {I : Type} (U : E ≃ₗᵢ[ℂ] F)

namespace Unbounded

def pairSpan (x y : I → E) :=
  (Submodule.span ℂ (range fun i => (x i,y i))).topologicalClosure

theorem map_pairs {x y : I → E} {v w : I → F} (hx : ∀ i, U (x i) = v i)
    (hy : ∀ i, U (y i) = w i) {a b : E} (h : (a,b) ∈ pairSpan x y) :
    (U a,U b) ∈ pairSpan v w := by
  let A := U.toLinearIsometry.toContinuousLinearMap
  let B := A.prodMap A
  have he : Submodule.span ℂ (range fun i => (x i,y i)) ≤ (pairSpan v w).comap B.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change (U (x i),U (y i)) ∈ pairSpan v w
    rw [hx,hy]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i,rfl⟩)
  exact Submodule.topologicalClosure_minimal _ he
    ((Submodule.isClosed_topologicalClosure _).preimage B.continuous) h

theorem pairs_iff {x y : I → E} {v w : I → F} (hx : ∀ i, U (x i) = v i)
    (hy : ∀ i, U (y i) = w i) (a b : E) :
    (a,b) ∈ pairSpan x y ↔ (U a,U b) ∈ pairSpan v w := by
  refine ⟨map_pairs U hx hy,fun h => ?_⟩
  have he := map_pairs U.symm
    (fun i => (U.symm_apply_eq.mpr (hx i).symm))
    (fun i => (U.symm_apply_eq.mpr (hy i).symm)) h
  simpa only [LinearIsometryEquiv.symm_apply_apply] using! he

def unitaryPull (A : F →L[ℂ] F) : E →L[ℂ] E :=
  U.symm.toLinearIsometry.toContinuousLinearMap.comp (A.comp U.toLinearIsometry.toContinuousLinearMap)

theorem unitaryPull_eq (A : F →L[ℂ] F) (u : E) : U (unitaryPull U A u) = A (U u) :=
  U.apply_symm_apply _

end Unbounded

open Unbounded

namespace UnitaryLine

def pullLine (V : UnitaryLine F) : UnitaryLine E where
  U t := unitaryPull U (V.U t)
  zero u := by apply U.injective; rw [unitaryPull_eq,V.zero]
  add s t u := by apply U.injective; rw [unitaryPull_eq,unitaryPull_eq,unitaryPull_eq,V.add]
  isometry t x y := by
    rw [← U.inner_map_map,← U.inner_map_map x y,unitaryPull_eq,unitaryPull_eq,V.isometry]
  continuous u := U.symm.continuous.comp (V.continuous (U u))

theorem pullLine_graph (V : UnitaryLine F) (x y : E) :
    (x,y) ∈ (pullLine U V).generator.graph ↔ (U x,U y) ∈ V.generator.graph := by
  rw [graph_iff,graph_iff]
  constructor
  · intro h
    let A := U.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
    have ht := A.hasFDerivAt.comp_hasDerivAt 0 h
    change HasDerivAt (fun t => U (unitaryPull U (V.U t) x)) (U (Complex.I • y)) 0 at ht
    simpa only [unitaryPull_eq,map_smul] using! ht
  intro h
  let A := U.symm.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  have ht := A.hasFDerivAt.comp_hasDerivAt 0 h
  change HasDerivAt (fun t => U.symm (V.U t (U x))) (U.symm (Complex.I • U y)) 0 at ht
  rw [map_smul,LinearIsometryEquiv.symm_apply_apply] at ht
  exact ht

end UnitaryLine

namespace Last.Data
variable [CompleteSpace F] (d : Data F)

def transfer (s : ℝ) := unitaryPull U (d.heat s)

def physicalTime := UnitaryLine.pullLine U (d.along timeAxis)

theorem transfer_eq (s : ℝ) (u : E) : U (d.transfer U s u) = d.heat s (U u) :=
  unitaryPull_eq U _ _

theorem physical_graph (x y : E) :
    (x,y) ∈ (d.physicalTime U).generator.graph ↔ (U x,U y) ∈ d.hamiltonian.graph :=
  UnitaryLine.pullLine_graph U (d.along timeAxis) _ _

theorem transfer_graph (x y : E) :
    (x,y) ∈ (d.physicalTime U).generator.graph ↔
      HasDerivWithinAt (fun t => d.transfer U t x) (-y) (Ici 0) 0 := by
  rw [d.physical_graph,d.heat_generator]
  constructor
  · intro h
    let A := U.symm.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
    have ht := A.hasFDerivAt.comp_hasDerivWithinAt 0 h
    change HasDerivWithinAt (fun t => U.symm (d.heat t (U x))) (U.symm (-U y)) (Ici 0) 0 at ht
    rw [map_neg,LinearIsometryEquiv.symm_apply_apply] at ht
    exact ht
  intro h
  let A := U.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  have ht := A.hasFDerivAt.comp_hasDerivWithinAt 0 h
  change HasDerivWithinAt (fun t => U (d.transfer U t x)) (U (-y)) (Ici 0) 0 at ht
  simpa only [transfer_eq,map_neg] using! ht

end Last.Data
end TensorWightman.QFT
