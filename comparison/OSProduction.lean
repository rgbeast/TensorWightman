module

public import OSComparison
public import WightmanBridge

/-!
# Comparison against the production scalar Wightman data type

This external check uses the original OSReconstruction.Specification.Wightman
and its upstream comparator bridge at cf0904e34a7c146a9f312f601e3707dca4a87697.
The only additional code here composes the two checked equivalences.
No Euclidean existence theorem or application module is imported.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open TensorWightman.QFT.Scalar.TimeFirst
open TensorWightman.QFT
namespace TensorWightman.OS.Production

def unbundle : WightmanFunctions 3 ≃ OSReconstructionAudit.Wightman 3 where
  toFun := OSReconstructionAudit.Wightman.ofProduction
  invFun := OSReconstructionAudit.Wightman.toProduction
  left_inv := OSReconstructionAudit.Wightman.toProduction_ofProduction
  right_inv := OSReconstructionAudit.Wightman.ofProduction_toProduction

def equiv : WightmanFunctions 3 ≃ {W : Family // Axioms W} :=
  unbundle.trans ScalarBridge.equiv

theorem equiv_values (Z : WightmanFunctions 3) :
    raw (equiv Z).val = Z.W := rfl

theorem inverse_values (v : {W : Family // Axioms W}) :
    (equiv.symm v).W = raw v.val := rfl

def hierarchy (Z : WightmanFunctions 3) : ComponentData.Kernels Scalar.rank :=
  ScalarBridge.hierarchy (unbundle Z)

theorem values (Z : WightmanFunctions 3) :
    raw (toFirst (Scalar.forget (hierarchy Z))) = Z.W := by
  unfold hierarchy ScalarBridge.hierarchy
  rw [Scalar.forget_components,toFirst_toLast]
  rfl

theorem distributions (Z : WightmanFunctions 3) :
    ComponentData.WightmanAxioms (hierarchy Z) :=
  ScalarBridge.distributions _

theorem operators (Z : WightmanFunctions 3) :
    ∃ X : OperatorTheory.System Scalar.rank, X.Matches (hierarchy Z) :=
  ScalarBridge.operators _

theorem exact_range (D : ComponentData.Kernels Scalar.rank) :
    ComponentData.WightmanAxioms D ↔ ∃ Z : WightmanFunctions 3, @hierarchy Z = @D := by
  rw [ScalarBridge.exact_range]
  constructor
  · rintro ⟨Z,e⟩
    exact ⟨unbundle.symm Z,by unfold hierarchy; rw [unbundle.apply_symm_apply]; exact e⟩
  · rintro ⟨Z,e⟩
    exact ⟨unbundle Z,e⟩

#print axioms unbundle
#print axioms equiv
#print axioms equiv_values
#print axioms inverse_values
#print axioms values
#print axioms distributions
#print axioms operators
#print axioms exact_range

end TensorWightman.OS.Production
