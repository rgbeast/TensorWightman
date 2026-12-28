module

public import TensorWightman.HeatGenerator
public import TensorWightman.HeatGap

@[expose] public section

/-!
# Regularization by imaginary time

The semigroup is strongly continuous, is injective and maps every state
to the Hamiltonian domain at strictly positive time. For positive `s`
we construct the bounded product `H exp(-sH)` and bound its norm by `1/s`.
-/

noncomputable section
open MeasureTheory Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate ENNReal

namespace TensorWightman.QFT.Last.Data
open Profile Tube

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (d : Data E) {s : ℝ}

theorem heat_continuous (u : E) : Continuous (fun s => d.heat s u) := by
  let F := d.diagonal
  let f (t : ℝ) (z : F.X) := (damping t (F.energy z) : ℂ) * F.ψ u z
  apply continuous_iff_continuousAt.mpr
  intro s
  refine @PVM.Family.strong E _ _ _ _ F ℝ (𝓝 s) _ (fun t => d.heat t u)
    f (d.heat s u) (fun z => 4 * ‖F.ψ u z‖^2)
    (Eventually.of_forall fun t => d.heat_eval t u) ?_ ((F.square u).const_mul 4) ?_
  · have hb (t : ℝ) (z : F.X) : ‖f t z‖ ≤ ‖F.ψ u z‖ := by
      dsimp only [f]
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (damping_norm _ _)
    apply Eventually.of_forall
    intro t
    filter_upwards [d.heat_eval s u] with z he
    have hn := (norm_sub_le (f t z) (f s z)).trans (add_le_add (hb t z) (hb s z))
    rw [← two_mul] at hn
    change F.ψ (d.heat s u) z = f s z at he
    rw [he]
    convert pow_le_pow_left₀ (norm_nonneg _) hn 2 using 1
    ring
  · filter_upwards [d.heat_eval s u] with z he
    have hc : Continuous (fun t => f t z) := by
      dsimp only [f,damping]
      fun_prop
    change F.ψ (d.heat s u) z = f s z at he
    rw [he]
    exact hc.tendsto _

theorem heat_injective (s : ℝ) : Injective (d.heat s) := by
  intro u v h
  apply d.diagonal.equal
  filter_upwards [d.heat_eval s u,d.heat_eval s v] with z hu hv
  rw [h,hv] at hu
  have hn : (damping s (d.diagonal.energy z) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  exact mul_left_cancel₀ hn hu.symm

theorem heat_positive (hs : 0 ≤ s) {u : E} (hu : u ≠ 0) : 0 < (⟪u,d.heat s u⟫_ℂ).re := by
  have hn : d.heat (s/2) u ≠ 0 := by
    intro h
    exact hu (d.heat_injective _ (h.trans (map_zero _).symm))
  rw [← add_halves s,d.heat_square (div_nonneg hs (by norm_num))]
  exact sq_pos_of_pos (norm_pos_iff.mpr hn)

lemma heat_rate_bound (hs : 0 < s) (e : ℝ) :
    ‖((max 0 e * damping s e : ℝ) : ℂ)‖ ≤ s⁻¹ := by
  rw [Complex.norm_real,Real.norm_eq_abs,damping,abs_of_nonneg
    (mul_nonneg (le_max_left _ _) (Real.exp_pos _).le),max_eq_left hs.le,
    Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),le_inv_mul_iff₀ hs]
  exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

theorem heat_rate (hs : 0 < s) :
    ∃ A : E →L[ℂ] E, (∀ u, (d.heat s u,A u) ∈ d.hamiltonian.graph) ∧ ‖A‖ ≤ s⁻¹ := by
  let F := d.diagonal
  let g (p : Four) := ((max 0 p.1 * damping s p.1 : ℝ) : ℂ)
  have hc : Continuous g := by
    dsimp only [g,damping]
    fun_prop
  obtain ⟨A,hA⟩ := F.exists_mult (g ∘ F.momentum) (hc.measurable.comp F.measurable)
    (C := s⁻¹) (fun z => heat_rate_bound hs (F.energy z))
  refine ⟨A,fun u => ?_,A.opNorm_le_bound (inv_nonneg.mpr hs.le) fun u => ?_⟩
  · rw [d.hamiltonian_diagonal]
    filter_upwards [hA u,d.heat_eval s u,d.energy_ae] with z hz he hp
    change F.ψ (A u) z = (↑(max 0 (F.energy z) * damping s (F.energy z)) : ℂ) * F.ψ u z at hz
    change 0 ≤ F.energy z at hp
    rw [max_eq_right hp,Complex.ofReal_mul,mul_assoc] at hz
    rw [he]
    exact hz
  · rw [← F.U.norm_map (A u),← F.U.norm_map u]
    have hi : 0 ≤ s⁻¹ := inv_nonneg.mpr hs.le
    rw [← Real.norm_of_nonneg hi,← norm_smul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hA u,Lp.coeFn_smul s⁻¹ (F.U u)] with z hz ht
    change ‖F.ψ (A u) z‖ ≤ ‖(s⁻¹ • F.U u) z‖
    rw [hz,ht,Pi.smul_apply,norm_smul,Real.norm_of_nonneg hi,norm_mul]
    exact mul_le_mul_of_nonneg_right (heat_rate_bound hs (F.energy z)) (norm_nonneg _)

theorem heat_smooth (hs : 0 < s) (u : E) : d.heat s u ∈ d.hamiltonian.domain :=
  LinearPMap.mem_domain_iff.mpr ⟨_, (d.heat_rate hs).choose_spec.1 u⟩

theorem heat_commutes (s : ℝ) {u y : E} (h : (u,y) ∈ d.hamiltonian.graph) :
    (d.heat s u,d.heat s y) ∈ d.hamiltonian.graph := by
  rw [d.hamiltonian_diagonal] at h ⊢
  filter_upwards [h,d.heat_eval s u,d.heat_eval s y] with z hz hu hy
  rw [hy,hu,hz,mul_left_comm]

end TensorWightman.QFT.Last.Data
