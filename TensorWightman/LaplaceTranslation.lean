module

public import TensorWightman.WindowCluster

@[expose] public section

/-!
# Real spatial translations on the Laplace tests

Translating a test and translating all its Euclidean points differ by
a silent test. This statement uses only one regularizing cutoff at a
time and also applies to the empty packet.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Tube Multi JointVacuum EuclideanStates
open Fields (Index)
open Lists (Cut)
open Wightman.System (positionTest position_germ)
open ComponentData (laplaceTest)

variable {n m : ℕ}

namespace JointVacuum

def spatially (x : Points n) (b : Space3) : Points n := fun i => x i + (0,b)

lemma spatially_mem {x : Points n} (hx : x ∈ chamber n) (b : Space3) :
    spatially x b ∈ chamber n :=
  positive_delta_shift hx (le_refl _)

lemma energy_shift (x p : Points n) (b : Space3) :
    Cut.energy (delta n (spatially x b)) p =
      (↑(mink (0,b) (∑ i, p i)) : ℂ) * Complex.I + Cut.energy (delta n x) p := by
  cases n with
  | zero =>
    rw [Subsingleton.elim (spatially x b) x]
    simp [mink,Pairing.dot]
  | succ n =>
    unfold spatially
    rw [delta_first,gaps_shift,delta_first,Cut.energy_split,Cut.energy_split,
      gaps_zero,gaps_zero]
    have et : Fin.tail (gaps (x 0 + (0,b)) x) = Fin.tail (gaps (x 0) x) := by
      funext i
      rw [Fin.tail,Fin.tail,gaps_succ,gaps_succ]
    rw [et,Cut.term,Cut.term,Wightman.System.delta]
    simp only [zero_mul,neg_zero,Complex.ofReal_zero,zero_add,add_assoc]

theorem spatial_difference {x : Points n} (hx : x ∈ chamber n) (b : Space3) :
    Silent (JointVacuum.translate n (Last.pos (0,b)) (laplaceTest (delta n x)) -
      laplaceTest (delta n (spatially x b))) := by
  intro p hp
  rw [map_sub,translate_momentum,laplaceTest,laplaceTest,momentum_position,momentum_position]
  filter_upwards [position_germ hx hp,position_germ (spatially_mem hx b) hp] with q he hf
  change oscillate (total n) (positionTest (delta n x)) (Last.pos (0,b)) q -
    positionTest (delta n (spatially x b)) q = 0
  rw [oscillate_apply,total_apply,wave_character,Last.pos.symm_apply_apply,he,hf,
    energy_shift,Complex.exp_add,character,sub_self]

theorem TailSupport.spatial_value {T : Functional n} (h : TailSupport T)
    {x : Points n} (hx : x ∈ chamber n) (b : Space3) :
    T (JointVacuum.translate n (Last.pos (0,b)) (laplaceTest (delta n x))) =
      T (laplaceTest (delta n (spatially x b))) := by
  apply sub_eq_zero.mp
  rw [← map_sub,← position_momentum (_ - _)]
  let W := T.comp (toPosition n).toContinuousLinearMap
  change W _ = 0
  rw [← map_zero W]
  exact germ_eq h (forwardCone_closed _) (spatial_difference hx b)

def lattice (k : ℕ) : Space3 := ((k:ℝ),0,0)

lemma lattice_step (k : ℕ) : Last.pos (0,lattice k) = ComponentData.Testing.steps k := by
  ext i
  fin_cases i <;> simp [Last.pos,lattice,ComponentData.Testing.steps,ComponentData.Testing.axis] <;> rfl

end JointVacuum

namespace ComponentData
variable {Tag : Type} {r : Tag → ℕ} {D : Kernels r}

theorem Kinematics.shifted_pair (h : Kinematics D)
    (i : Fin n → Index r) (j : Fin m → Index r)
    {x : Points n} {y : Points m} (hx : x ∈ chamber n) (hy : y ∈ chamber m) (b : Space3) :
    mixed D ⟨n,i,laplaceTest (delta n x)⟩
      ((⟨m,j,laplaceTest (delta m y)⟩ : TestPacket r).move (Last.pos (0,b))) =
      D ((Cut.atLength n m).join i j) (laplaceTest ((Cut.atLength n m).fuse
        (delta n x) (delta m (spatially y b)))) := by
  let a : TestPacket r := ⟨n,i,laplaceTest (delta n x)⟩
  exact ((h.row_support a j).spatial_value hy b).trans
    ((h.invariant _).fuse (tails_of_conserved (h.spectrum _)) (Cut.atLength n m)
      hx (spatially_mem hy b))

end ComponentData
end TensorWightman.QFT
