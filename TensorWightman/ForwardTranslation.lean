module

public import TensorWightman.ForwardExtension
public import TensorWightman.KinematicGram

@[expose] public section

/-!
# Complex common translation invariance

Carrier information alone need not rule out normal derivatives at
zero total momentum. The argument uses exact pinning by real
translation invariance before comparing exponential tests.
-/

noncomputable section
open Set Function Filter Topology
open scoped Real InnerProductSpace RealInnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.Forward
open Profile Tube JointVacuum
open Wightman.System (lower flip reset reset_continuous reset_causal)
open Scalar.TimeFirst (Point front)

variable {n : ℕ} {T : Functional n}

lemma step_shift (x : RealPoints n) (u : Point) {i : Fin n} (hi : i ∈ afterFirst n) :
    step (x + fun _ => u) i = step x i := by
  have he : i.val ≠ 0 := hi
  simp only [step,dite_eq_right he,Pi.add_apply]
  abel

def shift (z : ComplexPoints n) (u : Fin 4 → ℂ) : ComplexPoints n := z + fun _ => u

lemma shift_parts (z : ComplexPoints n) (u : Fin 4 → ℂ) :
    realPart (shift z u) = realPart z + (fun _ μ => (u μ).re) ∧
    imagPart (shift z u) = imagPart z + (fun _ μ => (u μ).im) := ⟨rfl,rfl⟩

lemma shift_domain (z : ComplexPoints n) (u : Fin 4 → ℂ) :
    shift z u ∈ domain (afterFirst n) ↔ z ∈ domain (afterFirst n) := by
  change imagPart (shift z u) ∈ Directions _ ↔ _
  rw [(shift_parts z u).2]
  exact forall_congr' fun _ => forall_congr' fun hi => by rw [margin,step_shift _ _ hi]; rfl

def ZeroFirst (p : Points n) : Prop := ∀ i, i ∉ afterFirst n → p i = 0

lemma zero_reset (p : Points n) : ZeroFirst (lower n (reset p)) := by
  intro i hi
  have h0 : i.val = 0 := Classical.byContradiction hi
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have hi' : i = 0 := Fin.ext h0
    subst i
    change ((0:ℝ),-(0:Space3)) = (0 : Four)
    simp

lemma phase_shift (x : RealPoints n) (u : Point) {p : Points n} (hp : ZeroFirst p) :
    phase n (x + fun _ => u) p = phase n x p := by
  apply Complex.ext
  · rw [phase_pure,phase_pure]
  rw [phase_im,phase_im]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ afterFirst n
  · rw [step_shift _ _ hi]
  rw [hp i hi,map_zero,inner_zero_left,inner_zero_left]

lemma complexPhase_shift (z : ComplexPoints n) (u : Fin 4 → ℂ) {p : Points n}
    (hp : ZeroFirst p) : complexPhase n (shift z u) p = complexPhase n z p := by
  change phase n (realPart (shift z u)) p + Complex.I * phase n (imagPart (shift z u)) p =
    phase n (realPart z) p + Complex.I * phase n (imagPart z) p
  rw [(shift_parts z u).1,(shift_parts z u).2,phase_shift _ _ hp,phase_shift _ _ hp]

lemma equal_on_slice (h : ShiftInvariant T) (hs : TailSupport T)
    {L M : Residual.Form (Points n)}
    (hl : L ∈ Residual.interior (carrier (afterFirst n)))
    (hm : M ∈ Residual.interior (carrier (afterFirst n)))
    (he : ∀ p, ZeroFirst p → L p = M p) :
    relative T (Residual.packet (carrier (afterFirst n)) L) =
      relative T (Residual.packet (carrier (afterFirst n)) M) := by
  apply h.zero_slice hs (F := flip n (Residual.packet _ L)) (G := flip n (Residual.packet _ M))
  intro p hp
  let e := lower n ∘ @reset n
  have h0 : e p ∈ carrier (afterFirst n) :=
    ⟨fun i => Corr.down_future (reset_causal hp i) 0,zero_reset p⟩
  have ht := ((lower n).continuous.comp (reset_continuous n)).tendsto p
  filter_upwards [(Residual.packet_near hl h0).comp_tendsto ht,
    (Residual.packet_near hm h0).comp_tendsto ht] with q hq hr
  exact hq.trans ((congrArg Complex.exp (he _ (zero_reset q))).trans hr.symm)

theorem kernel_shift (h : ShiftInvariant T) (hs : TailSupport T)
    {z : ComplexPoints n} (hz : z ∈ domain (afterFirst n)) (u : Fin 4 → ℂ) :
    kernel (afterFirst n) T (shift z u) = kernel (afterFirst n) T z :=
  equal_on_slice h hs (phase_interior ((shift_domain _ _).mpr hz)) (phase_interior hz)
    fun _ hp => complexPhase_shift z u hp

end TensorWightman.QFT.Forward

namespace TensorWightman.QFT.ComponentData
open Profile Tube JointVacuum Forward
open Fields (Index)

theorem Kinematics.tube_shift {Tag : Type} {r : Tag → ℕ} {D : Kernels r} (h : Kinematics D)
    {n : ℕ} (i : Fin n → Index r) {z : ComplexPoints n} (hz : z ∈ Forward.domain (afterFirst n))
    (u : Fin 4 → ℂ) :
    Forward.kernel (afterFirst n) (D i) (Forward.shift z u) =
      Forward.kernel (afterFirst n) (D i) z :=
  kernel_shift (h.invariant _) (tails_of_conserved (h.spectrum _)) hz u

end TensorWightman.QFT.ComponentData
