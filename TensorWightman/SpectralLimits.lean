module

public import TensorWightman.Heat

@[expose] public section

/-!
# Strong limits in the simultaneous spectral representation

Fatou's lemma identifies an almost everywhere pointwise limit with a
strong limit, when both are known. In the other direction we use
dominated convergence. Neither finiteness of the ambient measure nor
separability of the state space is required.
-/

noncomputable section
open MeasureTheory Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate ENNReal

namespace TensorWightman.QFT.PVM.Family

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {P : PVM E} (F : Family P)
    {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {A : ι → E} {f : ι → F.X → ℂ} {u : E}

lemma psi_sub (x y : E) :
    ∀ᵐ z ∂F.measure, F.ψ (x-y) z = F.ψ x z - F.ψ y z := by
  unfold ψ
  rw [map_sub]
  exact Lp.coeFn_sub _ _

lemma psi_smul (c : ℂ) (x : E) : ∀ᵐ z ∂F.measure, F.ψ (c • x) z = c * F.ψ x z := by
  unfold ψ
  rw [_root_.map_smul]
  exact Lp.coeFn_smul _ _

lemma psi_neg (x : E) : ∀ᵐ z ∂F.measure, F.ψ (-x) z = -(F.ψ x z) := by
  unfold ψ
  rw [map_neg]
  exact Lp.coeFn_neg _

lemma psi_slope (a : ℝ → E) (t : ℝ) :
    ∀ᵐ z ∂F.measure, F.ψ (slope a 0 t) z = t⁻¹ • (F.ψ (a t) z - F.ψ (a 0) z) := by
  rw [slope_def_module,sub_zero,← Complex.coe_smul]
  filter_upwards [F.psi_smul _ (a t - a 0),F.psi_sub (a t) (a 0)] with z hz he
  rw [hz,he,← Complex.coe_smul,smul_eq_mul]

theorem pointwise [l.NeBot] {g : F.X → ℂ}
    (ha : Tendsto A l (𝓝 u))
    (he : ∀ i, ∀ᵐ z ∂F.measure, F.ψ (A i) z = f i z)
    (hg : ∀ᵐ z ∂F.measure, Tendsto (fun i => f i z) l (𝓝 (g z))) :
    ∀ᵐ z ∂F.measure, F.ψ u z = g z := by
  obtain ⟨a,ht⟩ := exists_seq_tendsto l
  let B (n : ℕ) := A (a n) - u
  let H (n : ℕ) (z : F.X) := ENNReal.ofReal (‖F.ψ (B n) z‖^2)
  have hm (n : ℕ) : Measurable (H n) := ((F.measurable_ψ (B n)).norm.pow_const 2).ennreal_ofReal
  have hi (n : ℕ) : (∫⁻ z, H n z ∂F.measure) = ENNReal.ofReal (‖B n‖^2) := by
    rw [← F.norm (B n),ofReal_integral_eq_lintegral_ofReal (F.square _)
      (ae_of_all _ fun _ => sq_nonneg _)]
  have hb : Tendsto B atTop (𝓝 0) := by
    simpa only [comp_def,sub_self] using! (ha.comp ht).sub_const u
  have ht' : Tendsto (fun n => ∫⁻ z, H n z ∂F.measure) atTop (𝓝 0) := by
    simp_rw [hi]
    simpa using! ENNReal.tendsto_ofReal (hb.norm.pow 2)
  have hz := (lintegral_eq_zero_iff (Measurable.liminf hm)).mp
    (le_zero_iff.mp ((lintegral_liminf_le hm).trans ht'.liminf_eq.le))
  have haux (n : ℕ) : ∀ᵐ z ∂F.measure, F.ψ (B n) z = f (a n) z - F.ψ u z := by
    filter_upwards [F.psi_sub (A (a n)) u,he (a n)] with z h1 h2
    exact h1.trans (by rw [h2])
  filter_upwards [hz,hg,ae_all_iff.mpr haux] with z h0 h1 h2
  have h3 : Tendsto (fun n => F.ψ (B n) z) atTop (𝓝 (g z - F.ψ u z)) :=
    ((h1.comp ht).sub_const (F.ψ u z)).congr (fun n => (h2 n).symm)
  have h4 : ENNReal.ofReal (‖g z - F.ψ u z‖^2) = 0 :=
    (ENNReal.tendsto_ofReal (h3.norm.pow 2)).liminf_eq.symm.trans h0
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (ENNReal.ofReal_eq_zero.mp h4) (sq_nonneg _))))).symm

theorem strong {b : F.X → ℝ}
    (he : ∀ᶠ i in l, ∀ᵐ z ∂F.measure, F.ψ (A i) z = f i z)
    (hb : ∀ᶠ i in l, ∀ᵐ z ∂F.measure, ‖f i z - F.ψ u z‖^2 ≤ b z)
    (hi : Integrable b F.measure)
    (hg : ∀ᵐ z ∂F.measure, Tendsto (fun i => f i z) l (𝓝 (F.ψ u z))) :
    Tendsto A l (𝓝 u) := by
  let H (i : ι) (z : F.X) := ‖f i z - F.ψ u z‖^2
  have ha : ∀ᶠ i in l, H i =ᵐ[F.measure] fun z => ‖F.ψ (A i-u) z‖^2 := by
    filter_upwards [he] with i h
    filter_upwards [F.psi_sub (A i) u,h] with z h1 h2
    rw [h1,h2]
  have hm : ∀ᶠ i in l, AEStronglyMeasurable (H i) F.measure :=
    ha.mono fun i h => (F.square (A i-u)).1.congr h.symm
  have hn : ∀ᶠ i in l, ∀ᵐ z ∂F.measure, ‖H i z‖ ≤ b z := by
    filter_upwards [hb] with i h
    filter_upwards [h] with z h'
    change ‖‖f i z - F.ψ u z‖^2‖ ≤ b z
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact h'
  have ht : ∀ᵐ z ∂F.measure, Tendsto (fun i => H i z) l (𝓝 ((0 : F.X → ℝ) z)) := by
    filter_upwards [hg] with z h
    simpa using! ((h.sub_const (F.ψ u z)).norm.pow 2)
  have hd := (tendsto_integral_filter_of_dominated_convergence b hm hn hi ht).sqrt
  simp only [Pi.zero_apply,integral_zero,Real.sqrt_zero] at hd
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply hd.congr'
  filter_upwards [ha] with i h
  rw [integral_congr_ae h,F.norm,Real.sqrt_sq (norm_nonneg _)]

end TensorWightman.QFT.PVM.Family
