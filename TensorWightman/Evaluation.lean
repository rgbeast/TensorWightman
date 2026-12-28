module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

@[expose] public section

/-- Point evaluation on the complex Schwartz space as a continuous linear map. -/
noncomputable def TensorWightman.pointEvaluation {X : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (x : X) : SchwartzMap X ℂ →L[ℂ] ℂ :=
  (BoundedContinuousFunction.evalCLM ℂ x).comp
    (SchwartzMap.toBoundedContinuousFunctionCLM ℂ X ℂ)

@[simp] theorem TensorWightman.pointEvaluation_apply {X : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (x : X) (f : SchwartzMap X ℂ) :
    TensorWightman.pointEvaluation x f = f x := rfl
