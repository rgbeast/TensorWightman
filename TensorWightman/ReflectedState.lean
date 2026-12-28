module

public import TensorWightman.ReflectionBump
public import TensorWightman.ForwardSamples

/-!
# The reflected test as a vector in the original Hilbert space

The norm identity is derived for one self-adjoint label. No finite
tensor presentation of the other labels is used.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
open Set Function Filter Topology MeasureTheory Metric
open scoped Real ContDiff InnerProductSpace ComplexConjugate
open TensorWightman TensorWightman.QFT TensorWightman.QFT.Wightman
open Profile Tube JointVacuum Reconstruction Forward

namespace TensorWightman.QFT.ReflectedState
open TimeSections ReflectionBump
open _root_.TensorWightman.QFT.Multi (delta)
open _root_.TensorWightman.QFT.ComponentData (laplaceTest)
variable {L : Type} [AddCommGroup L] [Module ℂ L] (M : Model L)
  {n : ℕ}

def site (x : H4) : Points 1 := fun _ => (x 3,x 0,x 1,x 2)
def label (u : L) : Fin 1 → L := fun _ => u
def both (u : L) : Fin 2 → L := fun _ => u
def split := Lists.Cut.atLength 1 1

lemma as_points (p : H4 × H4) :
    testPoint p = reflectedPoint split (site p.1) (site p.2) := by
  apply congrArg wick
  funext i
  fin_cases i <;> rfl

lemma inside {x : H4} (hx : ReflectionBump.positive x) : site x ∈ chamber 1 := by
  intro i
  fin_cases i
  exact hx

def ket (u : L) (x : H4) : M.Space :=
  M.fields.system.point (label u) (delta 1 (site x))

lemma evaluate (i : Fin n → L) (x : Points n) :
    M.distribution i (laplaceTest x) =
      ⟪M.data.o.Ω,M.fields.system.point i x⟫_ℂ := by
  change ⟪M.data.o.Ω,M.fields.system.positions i (toMomentum n
    (toPosition n (System.positionTest x)))⟫_ℂ = _
  rw [momentum_position]
  rfl

theorem gram (hw : M.fields.system.Fixed) {u : L} (hu : M.fields.adjointLabel u = u)
    (hi : ShiftInvariant (M.distribution (both u))) (hs : TailSupport (M.distribution (both u)))
    {x y : H4} (hx : ReflectionBump.positive x) (hy : ReflectionBump.positive y) :
    ⟪ket M u x,ket M u y⟫_ℂ =
      kernel (afterFirst 2) (M.distribution (both u)) (testPoint (x,y)) := by
  rw [as_points,reflected_value hi hs split (inside hx) (inside hy),evaluate]
  have hl : M.fields.system.stitch split (label u) (label u) = both u := by
    have he : M.fields.system.adjointLabel ∘ label u = label u :=
      funext fun _ => hu
    rw [System.stitch,he]
    funext j
    fin_cases j <;> rfl
  unfold ket
  rw [System.gram split hw _ _ (inside hx) (inside hy),hl]

def weighted (u : L) (f : H4 → ℝ) (x : H4) : M.Space :=
  (f x : ℂ) • ket M u x

def vector (u : L) (f : H4 → ℝ) : M.Space := ∫ x, weighted M u f x

variable {K : H4 × H4 → ℂ} {f : H4 → ℝ}

lemma ket_cont (u : L) {x : H4} (hx : ReflectionBump.positive x) :
    ContinuousAt (ket M u) x := by
  have hs : Continuous site := by unfold site; fun_prop
  have hp : delta 1 (site x) ∈ Tube.positive 1 := inside hx
  exact ((Cone.atPoint_cont (M.fields.system.distribution (label u))).continuousAt
    ((positive_open 1).mem_nhds hp)).comp (f := delta 1 ∘ site)
      ((delta 1).continuous.comp hs).continuousAt

lemma weighted_integrable (u : L) (h : Reading K f) : Integrable (weighted M u f) := by
  have hf := h.smooth.continuous
  have hs : tsupport (weighted M u f) ⊆ tsupport f := by
    apply closure_minimal _ (isClosed_tsupport f)
    intro x hx
    exact subset_tsupport _ (fun hz => hx (by simp [weighted,hz]))
  have hc : Continuous (weighted M u f) := by
    apply continuous_of_tsupport
    intro x hx
    exact ((Complex.continuous_ofReal.comp hf).continuousAt).smul (ket_cont M u (h.support (hs hx)))
  exact hc.integrable_of_hasCompactSupport (h.compact.of_isClosed_subset (isClosed_tsupport _) hs)

lemma perpendicular {u : L} (h : Reading K f) (hz : M.distribution (label u) = 0) :
    ⟪M.data.o.Ω,vector M u f⟫_ℂ = 0 := by
  rw [vector,← integral_inner (weighted_integrable M u h)]
  have hw (x : H4) : ⟪M.data.o.Ω,weighted M u f x⟫_ℂ = 0 := by
    rw [weighted,inner_smul_right,ket,← evaluate,hz]
    exact mul_zero _
  simp only [hw,integral_zero]

theorem identity {u : L} (h : Reading K f)
    (hk : ∀ x y, ReflectionBump.positive x → ReflectionBump.positive y →
      ⟪ket M u x,ket M u y⟫_ℂ = K (x,y)) :
    (∫ p, square f K p) = ⟪vector M u f,vector M u f⟫_ℂ := by
  have hi := weighted_integrable M u h
  have he (x y : H4) :
      square f K (x,y) = ⟪weighted M u f x,weighted M u f y⟫_ℂ := by
    by_cases hx : f x = 0
    · simp [square,weighted,hx]
    by_cases hy : f y = 0
    · simp [square,weighted,hy]
    rw [weighted,weighted,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
      hk _ _ (h.support (subset_tsupport _ hx)) (h.support (subset_tsupport _ hy)),
      square,Complex.real_smul,Complex.ofReal_mul,mul_assoc]
  have hi' : Integrable (square f K) ((volume : Measure H4).prod volume) := h.integrable
  change (∫ p, square f K p ∂(volume.prod volume)) = _
  rw [integral_prod _ hi']
  simp_rw [he,integral_inner hi]
  rw [vector,← inner_conj_symm,← integral_inner hi,← integral_conj]
  exact integral_congr_ae (Eventually.of_forall (fun x => (inner_conj_symm _ _).symm))

theorem nonzero {u : L} (h : Reading K f)
    (hk : ∀ x y, ReflectionBump.positive x → ReflectionBump.positive y →
      ⟪ket M u x,ket M u y⟫_ℂ = K (x,y)) :
    vector M u f ≠ 0 := by
  intro hz
  have hp := h.strict
  rw [identity M h hk,hz,inner_zero_left,Complex.zero_re] at hp
  exact lt_irrefl _ hp

end TensorWightman.QFT.ReflectedState
