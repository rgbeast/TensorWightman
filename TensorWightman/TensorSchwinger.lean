module

public import TensorWightman.WightmanAxioms
public import TensorWightman.Example

@[expose] public section

/-!
# Tensor Schwinger functions from Lorentzian component distributions

For strictly ordered Euclidean times the function can be read directly
from the input distributions using the regularized Laplace packet.
The extension to distinct Euclidean events also covers equal times.
Statements here do not require an extension through coincident points.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.ComponentData
open Profile Tube Reconstruction JointVacuum Multi
open Fields (Index Args turn)
open TensorLabels (Space labels component)

variable {Tag : Type} {r : Tag → ℕ} {n : ℕ} {D : Kernels r}

/-- Lower spatial momentum indices, change from successive to individual
momenta and take the spacetime test corresponding to the resulting packet. -/
def laplaceTest (y : Points n) : JointTest n :=
  toPosition n (Lists.pull n (Wightman.System.flip n (euclideanTest y)))

def wickLabels (u : Fin n → Args r) : Fin n → Space r :=
  fun k => Wightman.contract component (Fields.wick (u k))

/-- Ordered value without constructing fields. -/
def laplace (D : Kernels r) (u : Fin n → Args r) (y : Points n) : ℂ :=
  extend (fun i : Fin n → Index r => D i) (wickLabels u) (laplaceTest y)

namespace WightmanAxioms
variable (h : WightmanAxioms D)

def components : Components h.data.distributions.words (labels r) r :=
  TensorLabels.Family.components (TensorLabels.canonical r)

def fields := TensorExample.fields h.words h.components

/-- Point Schwinger functions. Use the analyticity and invariance
statements on the set of injective spacetime configurations. -/
def schwinger (u : Fin n → Args r) (x : Points n) := h.fields.schwinger u x

theorem amplitude (u : Fin n → Args r) (F : RawTest n) :
    h.fields.amplitude u F =
      h.data.lifted (wickLabels u) (toPosition n (Lists.pull n (Wightman.System.flip n F))) := by
  let i := wickLabels u
  let G := Lists.pull n (Wightman.System.flip n F)
  change kernel h.words i G = _
  exact DFunLike.congr_fun (h.data.distributions.family.recovery h.words i) G

theorem reading (u : Fin n → Args r) (y : Points n) :
    h.fields.reading u y = laplace D u y :=
  h.amplitude u (euclideanTest y)

theorem ordered_value (u : Fin n → Args r) {a : Four} {x : Points n}
    (ha : gaps a x ∈ positive n) : h.schwinger u x = laplace D u (gaps a x) := by
  rw [schwinger,h.fields.schwinger_ordered (TensorExample.translations h.words) u ha,h.reading]

theorem laplace_analytic (h : WightmanAxioms D) (u : Fin n → Args r) :
    AnalyticOnNhd ℝ (laplace D u) (positive n) := by
  rw [← funext (h.reading u)]
  exact h.fields.analytic u

theorem analytic (u : Fin n → Args r) :
    AnalyticOnNhd ℝ (h.schwinger u) {x | Injective x} :=
  TensorExample.analytic h.words h.components u

theorem permutation (u : Fin n → Args r) (σ : Equiv.Perm (Fin n)) (x : Points n) :
    h.schwinger (u ∘ σ) (x ∘ σ) = h.schwinger u x :=
  TensorExample.symmetric h.words h.components u σ x

theorem translation (u : Fin n → Args r) {x : Points n} (hx : Injective x) (v : Four) :
    h.schwinger u (fun i => x i + v) = h.schwinger u x :=
  TensorExample.translate h.words h.components u hx v

theorem rotation (a : Axis) (t : ℝ) (u : Fin n → Args r) {x : Points n} (hx : Injective x) :
    h.schwinger u (a.rotate x t) = h.schwinger (turn a t ∘ u) x :=
  TensorExample.rotate h.words h.components a t u hx

def evaluate (F : Config r) := h.fields.evaluate F

lemma evaluate_pack (u : Fin n → Args r) (x : Points n) :
    h.evaluate (pack u x) = h.schwinger u x :=
  h.fields.evaluate_pack (TensorExample.translations h.words) u x

theorem time_reflection {I : Type} (F : I → Config r) (hf : ∀ i, Upper (F i)) :
    MatrixPositive (fun i j => h.evaluate (theta (F i) + F j)) :=
  (matrix_iff _).mpr (TensorExample.time_positive h.words h.components F hf)

theorem spatial_reflection {I : Type} (a : Axis) (F : I → Config r)
    (hf : ∀ i, Ahead a (F i)) :
    MatrixPositive (fun i j => h.evaluate (rho a (F i) + F j)) :=
  (matrix_iff _).mpr (TensorExample.spatial_positive h.words h.components a F hf)

end WightmanAxioms
end TensorWightman.QFT.ComponentData
