module

public import TensorWightman.JointSupport
public import TensorWightman.GramGap

@[expose] public section

/-!
# Equivalence of the energy and invariant mass gaps

For a proposed positive threshold `m` and spatial momentum `k`, take
the boost with parameter `k / m`. Its transformed energy is below `m`
exactly when the original squared mass is below `m²`. This includes
nonzero lightlike vectors and avoids a rest frame assumption.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Pairing

lemma test_boost (p : Four) {m : ℝ} (hm : 0 < m) (hp : 0 ≤ p.1) :
    (boost (m⁻¹ • p.2) p).1 < m ↔ mink p p < m^2 := by
  let b := m⁻¹ • p.2
  have hb : m • b = p.2 := smul_inv_smul₀ hm.ne' _
  have hd : dot b p.2 = m * dot b b := by
    conv_lhs => rw [← hb,dot_scale']
  have hs : dot p.2 p.2 = m * (m * dot b b) := by
    conv_lhs => rw [← hb,dot_scal,dot_scale']
  have hg := γ_sq b
  have he : (boost b p).1 - m = γ b * (p.1 - γ b * m) := by
    change γ b * p.1 - dot b p.2 - m = _
    rw [hd]
    linear_combination m * hg
  have hq : mink p p - m^2 = p.1^2 - (γ b * m)^2 := by
    rw [mink,hs]
    linear_combination m^2 * hg
  change (boost b p).1 < m ↔ _
  rw [← sub_neg,he,← mul_zero (γ b),mul_lt_mul_iff_right₀ (γ_pos _),sub_neg,
    ← sub_neg (a := mink p p),hq,sub_neg,sq_lt_sq,abs_of_nonneg hp,
    abs_of_pos (mul_pos (γ_pos _) hm)]

namespace Last

def energyBand (m : ℝ) := {p : H4 | p 3 ∈ Ioo 0 m}

def massBand (m : ℝ) := {p : H4 | p ≠ 0 ∧ square p < m^2}

lemma energy_open (m : ℝ) : IsOpen (energyBand m) :=
  isOpen_Ioo.preimage (show Continuous (fun p : H4 => p 3) by fun_prop)

lemma square_continuous : Continuous square := by
  have h : square = fun p : H4 => (p 3)^2 - (p 0 * p 0 + p 1 * p 1 + p 2 * p 2) :=
    funext fun p => by rw [square,magnitude]
  rw [h]
  fun_prop

lemma mass_open (m : ℝ) : IsOpen (massBand m) :=
  isOpen_ne_fun continuous_id continuous_const |>.inter
    (isOpen_lt square_continuous continuous_const)

lemma energy_subset (m : ℝ) : energyBand m ⊆ massBand m := by
  rintro p ⟨hp,h⟩
  refine ⟨?_,?_⟩
  · rintro rfl
    exact lt_irrefl (0 : ℝ) hp
  rw [square]
  exact lt_of_le_of_lt (sub_le_self _ (sq_nonneg _))
    ((sq_lt_sq).mpr (by rw [abs_of_pos hp,abs_of_pos (hp.trans h)]; exact h))

lemma dual_boost_apply (b : Space3) (p : H4) :
    mom (dualAction (proper (frame b)) p) = boost b (mom p) := by
  rw [dual_momentum]
  change out (into (B b)) (mom p) = _
  rw [out_into]
  rfl

lemma mass_to_energy {p : H4} (hp : p ∈ futureSet) {m : ℝ}
    (hm : 0 < m) (hs : p ∈ massBand m) :
    ∃ a : Proper, dualAction a p ∈ energyBand m := by
  let b := m⁻¹ • (mom p).2
  let a := proper (frame b)
  have hn : dualAction a p ≠ 0 := by
    intro he
    have h := dual_boost_apply b p
    rw [show dualAction (proper (frame b)) p = 0 from he,map_zero] at h
    exact hs.1 (mom.injective (((zero_iff b _).mp h.symm).trans (map_zero mom).symm))
  have hf := (dual_future a p).mpr hp
  refine ⟨a,lt_of_le_of_ne (norm_nonneg _ |>.trans hf) (fun h => hn (zero_of_time_zero hf h.symm)),?_⟩
  change (mom (dualAction (proper (frame b)) p)).1 < m
  rw [dual_boost_apply]
  exact (test_boost (mom p) hm ((mom_future p).mpr hp).1).mpr
    ((square_mom p) ▸ hs.2)

namespace Data
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (d : Data E)

theorem mass_gap_iff {m : ℝ} (hm : 0 < m) :
    d.J.projection (massBand m) = 0 ↔ d.J.projection (energyBand m) = 0 := by
  rw [d.J.support_iff (mass_open m),d.J.support_iff (energy_open m)]
  refine ⟨fun h => h.mono_left (energy_subset m),fun h => Set.disjoint_left.mpr ?_⟩
  intro p hp hs
  obtain ⟨a,ha⟩ := mass_to_energy (d.support_future hs) hm hp
  exact Set.disjoint_left.mp h ha (d.support_covariant a hs)

theorem mass_rayleigh_iff {m : ℝ} (hm : 0 < m) :
    d.J.projection (massBand m) = 0 ↔
      ∀ u y, (u,y) ∈ d.hamiltonian.graph → ⟪d.o.Ω,u⟫_ℂ = 0 →
        m * ‖u‖^2 ≤ (⟪u,y⟫_ℂ).re :=
  (d.mass_gap_iff hm).trans (d.energy_gap_iff m)

end Data
end Last

open JointVacuum ComponentData EuclideanStates

theorem ComponentData.WightmanAxioms.gram_mass_iff
    {Tag : Type} {r : Tag → ℕ} {D : Kernels r} (h : WightmanAxioms D)
    (V : Windows (Fields.Index r)) {M : Model (TensorLabels.Space r)} (k : Represents D M)
    {m : ℝ} (hm : 0 < m) :
    M.data.J.projection {p | p ≠ 0 ∧ Last.square p < m^2} = 0 ↔
      GramBound (h.sampled V).gram m :=
  (M.data.mass_gap_iff hm).trans (h.gram_gap_iff V k m)

end TensorWightman.QFT
