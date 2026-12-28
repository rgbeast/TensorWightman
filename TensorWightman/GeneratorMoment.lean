module

public import TensorWightman.TranslationGenerators

@[expose] public section

/-!
# The Fourier multiplier of the translation generator

Differentiation on compact spectral windows identifies the cross
coefficient of a graph pair. Countably many windows cover the whole
dual space. Square integrability of the frequency follows from the
Hilbert space norm, with no moment assumption on the initial law.
-/

noncomputable section
open MeasureTheory Function Set Filter Topology Metric
open scoped Real InnerProductSpace ComplexConjugate ENNReal

namespace TensorWightman.QFT.Last
open Profile

/-- The frequency seen along a real translation direction. -/
def frequency (v p : H4) : ℂ := (⟪p,v⟫_ℝ : ℂ)

lemma frequency_continuous (v : H4) : Continuous (frequency v) :=
  Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)

lemma derivative_wave (v p : H4) (t : ℝ) :
    HasDerivAt (fun s : ℝ => wave (s • v) p)
      (Complex.I * (frequency v p * wave (t • v) p)) t := by
  have hid : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    simpa using! Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)
  simp only [wave,frequency,real_inner_smul_right,Complex.ofReal_mul]
  convert ((hid.mul_const ((⟪p,v⟫_ℝ : ℂ))).mul_const Complex.I).cexp using 1
  ring

variable {μ : Measure H4}

theorem derivative_transform {g : H4 → ℂ} (v : H4) (hg : Integrable g μ)
    (hf : Integrable (fun p => g p * frequency v p) μ) :
    HasDerivAt (fun s : ℝ => ∫ p, g p * wave (s • v) p ∂μ)
      (Complex.I * ∫ p, g p * frequency v p ∂μ) 0 := by
  let F (s : ℝ) (p : H4) := g p * wave (s • v) p
  let D (s : ℝ) (p : H4) := Complex.I * (g p * frequency v p * wave (s • v) p)
  have he : F 0 = g := by funext p; simp [F]
  have hd : D 0 = fun p => Complex.I * (g p * frequency v p) := by funext p; simp [D]
  have hm (s : ℝ) : AEStronglyMeasurable (F s) μ :=
    hg.1.mul (wave_fixed _).aestronglyMeasurable
  have ha : AEStronglyMeasurable (D 0) μ := by
    rw [hd]
    exact (hf.const_mul _).1
  have hnorm (p : H4) (s : ℝ) : ‖D s p‖ ≤ ‖g p * frequency v p‖ := by
    simp only [D,norm_mul,Complex.norm_I,wave_norm,mul_one,one_mul,le_refl]
  have hh (p : H4) (s : ℝ) : HasDerivAt (fun x => F x p) (D s p) s := by
    dsimp only [D,F]
    convert (derivative_wave v p s).const_mul (g p) using 1
    ring
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (x₀ := 0) (Metric.ball_mem_nhds 0 zero_lt_one) (Eventually.of_forall hm)
    (he.symm ▸ hg) ha (ae_of_all _ fun p s _ => hnorm p s) hf.norm
    (ae_of_all _ fun p s _ => hh p s)).2
  rw [hd,integral_const_mul] at h
  exact h

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

namespace Data
variable (d : Data E) {v : H4} {u y : E}

lemma graph_cut {B : Set H4} (hb : MeasurableSet B)
    (hy : (u,y) ∈ (d.generator v).graph)
    (hf : IntegrableOn (frequency v) B (d.J.diagonal u)) :
    ∫ p in B, (d.laws.law u).cross y p ∂(d.J.diagonal u) =
      ∫ p in B, frequency v p ∂(d.J.diagonal u) := by
  let h := d.laws.law u
  have hd := ((innerSL ℂ (h.cut hb)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    ((d.generator_graph _ _ _).mp hy)
  change HasDerivAt (fun s : ℝ => ⟪h.cut hb,d.M.shift (s • v) u⟫_ℂ)
    ⟪h.cut hb,Complex.I • y⟫_ℂ 0 at hd
  simp_rw [h.cut_wave,inner_smul_right,h.cross_set] at hd
  have hi : Integrable (fun p => (1 : ℂ) * frequency v p) ((d.J.diagonal u).restrict B) := by
    simpa only [one_mul] using! hf
  have ht := derivative_transform v (integrable_const _) hi
  simp only [one_mul] at ht
  exact mul_left_cancel₀ Complex.I_ne_zero (hd.unique ht)

theorem cross_generator (hy : (u,y) ∈ (d.generator v).graph) :
    ⇑((d.laws.law u).cross y) =ᵐ[d.J.diagonal u] frequency v := by
  let B (n : ℕ) := closedBall (0 : H4) n
  have hm (n : ℕ) : MeasurableSet (B n) := measurableSet_closedBall
  have hh (n : ℕ) : IntegrableOn (frequency v) (B n) (d.J.diagonal u) :=
    (frequency_continuous v).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have he (n : ℕ) : ⇑((d.laws.law u).cross y) =ᵐ[(d.J.diagonal u).restrict (B n)] frequency v := by
    apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    · exact fun _ _ _ => ((d.laws.law u).cross_int y).restrict.restrict
    · exact fun _ _ _ => Integrable.restrict (hh n)
    · intro A hA _
      rw [Measure.restrict_restrict hA]
      exact d.graph_cut (hA.inter (hm n)) hy ((hh n).mono_set inter_subset_right)
  filter_upwards [ae_all_iff.mpr (fun n => (ae_restrict_iff' (hm n)).mp (he n))] with p hp
  obtain ⟨n,hn⟩ := exists_nat_gt ‖p‖
  exact hp n (mem_closedBall.mpr (by rw [dist_zero_right]; exact hn.le))

theorem finite_moment (hy : (u,y) ∈ (d.generator v).graph) :
    MemLp (frequency v) 2 (d.J.diagonal u) :=
  (Lp.memLp ((d.laws.law u).cross y)).mono (frequency_continuous v).aestronglyMeasurable
    ((d.cross_generator hy).mono (fun _ he => (congrArg norm he.symm).le))

end Data
end TensorWightman.QFT.Last
