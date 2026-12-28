module

public import TensorWightman.TruncatedAxioms
public import TensorWightman.SpatialCluster

@[expose] public section

/-!
# Translated packet pairs without assuming clustering

Each row of the pairing is a spectral distribution on the right tests.
Positivity and common translations give bounds uniform over all shifts.
-/

noncomputable section
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Tube JointVacuum Reconstruction EuclideanStates
open Fields (Index)
open Lists (Cut)

variable {n m : ℕ}

namespace JointVacuum

lemma cross_translate (F : JointTest n) (G : JointTest m) (x : H4) :
    cross (Cut.atLength n m) (translate n x F) (translate m x G) =
      translate (n+m) x (cross (Cut.atLength n m) F G) := by
  apply SchwartzMap.ext
  intro p
  simp only [cross_order,tensor_apply,translate_apply,dagger_apply,comp_def]

lemma move_back {Tag : Type} {r : Tag → ℕ} (a : PositionPacket (Index r)) (x : H4) :
    (a.move (-x)).move x = a := by
  have h : translate a.size x (translate a.size (-x) a.test) = a.test := by
    apply SchwartzMap.ext
    intro p
    simp only [translate_apply,sub_neg_eq_add,sub_add_cancel]
  simp only [PositionPacket.move]
  erw [h]

end JointVacuum

namespace ComponentData
variable {Tag : Type} {r : Tag → ℕ} {D : Kernels r}

/-- No constraint on the displacements is needed for the density argument. -/
def Factorizes (D : Kernels r) (z : ℕ → H4) (a b : TestPacket r) : Prop :=
  Tendsto (fun k => mixed D a (b.move (z k))) atTop
    (𝓝 (conj (D a.labels a.test) * D b.labels b.test))

namespace Kinematics
variable (h : Kinematics D)
include h

theorem common_move (a b : TestPacket r) (x : H4) :
    mixed D (a.move x) (b.move x) = mixed D a b := by
  simp only [mixed,PositionPacket.move,cross_translate]
  exact h.invariant _ x _

theorem left_move (a b : TestPacket r) (x : H4) :
    mixed D a (b.move x) = mixed D (a.move (-x)) b := by
  simpa only [move_back] using! h.common_move (a.move (-x)) b x

theorem mixed_star (a b : TestPacket r) : conj (mixed D a b) = mixed D b a := by
  let X := h.data.positive.realize.vectors
  exact (congrArg (starRingEnd ℂ) (X.gram a b).symm).trans
    (inner_conj_symm _ _ |>.trans (X.gram b a))

theorem mixed_bound (a b : TestPacket r) (x : H4) :
    ‖mixed D a (b.move x)‖ ≤ Real.sqrt (mixed D a a).re * Real.sqrt (mixed D b b).re := by
  let X := h.data.positive.realize.vectors
  have hd (p : TestPacket r) : Real.sqrt (mixed D p p).re = ‖X.ket p‖ := by
    change Real.sqrt (mixed h.data.D p p).re = _
    rw [← X.gram]
    exact (congrArg Real.sqrt (inner_self_eq_norm_sq (𝕜 := ℂ) _)).trans
      (Real.sqrt_sq (norm_nonneg _))
  rw [← h.common_move b b x,hd,hd]
  change ‖mixed h.data.D a _‖ ≤ _
  rw [← X.gram]
  exact norm_inner_le_norm _ _

theorem swap_limit {z : ℕ → H4} {a b : TestPacket r} (he : Factorizes D z a b) :
    Factorizes D (-z) b a := by
  have ht := (Complex.continuous_conj.tendsto _).comp he
  rw [map_mul,starRingEnd_self_apply,mul_comm] at ht
  apply ht.congr'
  filter_upwards with k
  rw [Function.comp_apply,h.mixed_star,Pi.neg_apply,h.left_move b a,neg_neg]

end Kinematics

def row (D : Kernels r) (a : TestPacket r) (j : Fin m → Index r) : Functional m :=
  let C := Cut.atLength a.size m
  (D (C.join a.labels j)).comp (crossRight C a.test)

lemma row_apply (a : TestPacket r) (j : Fin m → Index r) (F : JointTest m) :
    row D a j F = mixed D a ⟨m,j,F⟩ := rfl

theorem Kinematics.row_support (h : Kinematics D) (a : TestPacket r) (j : Fin m → Index r) :
    TailSupport (row D a j) := by
  intro F _ hz
  have he : Silent (toPosition m F) := by
    unfold Silent
    rw [momentum_position]
    exact hz
  exact Conserved.cross_zero (h.spectrum _) _ (Or.inr he)

end ComponentData
end TensorWightman.QFT
