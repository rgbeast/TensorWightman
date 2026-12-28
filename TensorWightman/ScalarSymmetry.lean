module

public import TensorWightman.ScalarPositivity
public import TensorWightman.SpatialCluster
public import TensorWightman.VacuumSlice

@[expose] public section

/-!
# Scalar symmetry and spatial clustering

Split common translations from the proper orthochronous action. In
the presence of the remaining axioms the cluster condition can be
tested uniformly over purely spatial translations of one block.
-/

noncomputable section
open Set Filter Function Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.Scalar
open Profile Reconstruction JointVacuum ComponentData

variable {W : Family} {n m : ℕ}

def Translations (W : Family) : Prop := ∀ n, ShiftInvariant (W n)

def LorentzInvariant (W : Family) : Prop :=
  ∀ {n : ℕ} (g : Last.Proper) (F G : JointTest n),
    (∀ x, G x = F (fun i => (g.val⁻¹).val (x i))) → W n F = W n G

lemma affine_iff : AffineInvariance W ↔ Translations W ∧ LorentzInvariant W := by
  constructor
  · intro h
    refine ⟨fun n a F => ?_,fun {n} g F G e => ?_⟩
    · rw [← act_translate]
      exact AffineInvariance.iff_act.mp h _ _
    · apply h ⟨g,0⟩
      simpa only [sub_zero] using! e
  intro h
  apply AffineInvariance.iff_act.mpr
  intro n g F
  let G := act n ⟨g.lin,0⟩ F
  have he : W n F = W n G := by
    apply h.2 g.lin
    intro x
    simp only [G,act_apply,sub_zero]
  have ht : act n g F = translate n g.offset G := by
    apply SchwartzMap.ext
    intro x
    simp only [G,act_apply,translate_apply,sub_zero]
  rw [ht,h.1 n g.offset G,he]

def Spatial (W : Family) : Prop :=
  ∀ {n m : ℕ} (F : JointTest n) (G : JointTest m) (ε : ℝ), 0 < ε →
    ∃ R : ℝ, 0 < R ∧ ∀ a : H4, a 3 = 0 → R < ‖Last.spatial a‖ →
      ‖W (n+m) (JointVacuum.tensor F (translate m a G)) - W n F * W m G‖ < ε

theorem Axioms.spatial (h : Axioms W) : Spatial W := by
  intro n m F G
  exact ((axioms_iff W).mp h).spatial (fun _ => label) (fun _ => label) F G

theorem kinematics_of (hn : ∀ F : JointTest 0, W 0 F = F 0)
    (hp : Positive W) (hh : Hermitian W) (ht : Translations W)
    (hl : LorentzInvariant W) (hc : Local W) (hs : Spectrum W) :
    Kinematics (components W) := by
  refine ⟨fun _ => normalized_iff.mp hn,?_,?_,?_,fun {_} _ => hs _⟩
  · intro α s a c
    exact matrix_of_positive hp hh s (fun k => ⟨(a k).size,(a k).test⟩) c
  · intro n g i F
    rw [contraction]
    exact AffineInvariance.iff_act.mp (affine_iff.mpr ⟨ht,hl⟩) g F
  · intro n _ k F hf he
    exact hc k F hf he

theorem of_spatial (hk : Kinematics (components W)) (h : Spatial W) : Axioms W := by
  apply (axioms_iff W).mpr
  apply hk.wightman_of_spatial
  intro n m _ _ F G
  exact h F G

end TensorWightman.QFT.Scalar
