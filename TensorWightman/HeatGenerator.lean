module

public import TensorWightman.SpectralDerivative

@[expose] public section

/-!
# The physical Hamiltonian as the generator of the heat semigroup

The graph is identified in both directions, including the domain
condition at zero. The proof uses the same spectral representation
for real and imaginary time translations.
-/

noncomputable section
open MeasureTheory Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate ENNReal

namespace TensorWightman.QFT.Last.Data
open Profile Tube

lemma real_derivative (q : Four) (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => character (s,0) q * c)
      ((Complex.I * ↑q.1 * c) * character (t,0) q) t := by
  have he (s : ℝ) : character (s,0) q = Complex.exp (↑(s*q.1) * Complex.I) := by
    simp [character,mink,Pairing.dot]
  simp_rw [he]
  convert ((((hasDerivAt_id' t).mul_const q.1).ofReal_comp.mul_const Complex.I).cexp.mul_const c)
    using 1
  simp only [one_mul]
  ring

lemma damping_derivative {e : ℝ} (he : 0 ≤ e) (c : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => (damping s e : ℂ) * c)
      (-(↑e * c) * ↑(damping t e)) (Ici 0) t := by
  have hd (s : ℝ) (hs : 0 ≤ s) : damping s e = Real.exp (-(s*e)) := by
    rw [damping,max_eq_left hs,max_eq_right he]
  have hder : HasDerivAt (fun s : ℝ => (Real.exp (-(s*e)) : ℂ) * c)
      (-(↑e * c) * ↑(damping t e)) t := by
    rw [hd t ht]
    convert (((hasDerivAt_id' t).mul_const e).neg.exp.ofReal_comp.mul_const c) using 1
    all_goals simp [Pi.neg_apply,Complex.ofReal_neg,Complex.ofReal_mul]; ring
  exact hder.hasDerivWithinAt.congr (fun s hs => by rw [hd s hs]) (by rw [hd t ht])

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (d : Data E)

/-- This preliminary graph formula needs no sign condition on the energy. -/
theorem time_derivative {P : PVM E} (F : P.Family) {A : Action E} (hc : A.Represents P.μ)
    (u y : E) :
    HasDerivAt (fun t : ℝ => A.T (t,0) u) (Complex.I • y) 0 ↔
      ∀ᵐ z ∂F.measure, F.ψ y z = (F.energy z : ℂ) * F.ψ u z := by
  let f (z : F.X) (t : ℝ) := character (t,0) (F.momentum z) * F.ψ u z
  let g (z : F.X) (t : ℝ) :=
    (Complex.I * ↑(F.energy z) * F.ψ u z) * character (t,0) (F.momentum z)
  have hn : (𝓝[(univ : Set ℝ) \ {0}] (0 : ℝ)).NeBot := by
    rw [← compl_eq_univ_sdiff]
    infer_instance
  have hd := @PVM.Family.differentiate E _ _ _ _ F univ convex_univ (mem_univ _) hn
    (fun t => A.T (t,0) u) f g
    (fun t => F.translate hc _ u)
    (ae_of_all _ fun z t _ => (real_derivative _ _ _).hasDerivWithinAt)
    (ae_of_all _ fun z t _ => by simp only [g,norm_mul,PVM.Family.char_norm,le_refl])
    (Complex.I • y)
  rw [← hasDerivWithinAt_univ]
  refine hd.trans ?_
  have hg (z : F.X) : g z 0 = Complex.I * (↑(F.energy z) * F.ψ u z) := by
    simp [g,character,mink,Pairing.dot,mul_assoc]
  refine ⟨fun h => ?_,fun h => ?_⟩
  · filter_upwards [h,F.psi_smul Complex.I y] with z hz he
    rw [hg,he] at hz
    exact mul_left_cancel₀ Complex.I_ne_zero hz
  · filter_upwards [h,F.psi_smul Complex.I y] with z hz he
    rw [hg,he]
    exact congrArg (Complex.I * ·) hz

theorem hamiltonian_diagonal (u y : E) :
    (u,y) ∈ d.hamiltonian.graph ↔ ∀ᵐ z ∂d.diagonal.measure,
      d.diagonal.ψ y z = (d.diagonal.energy z : ℂ) * d.diagonal.ψ u z := by
  rw [d.generates]
  exact time_derivative d.diagonal d.spectral.coefficients u y

lemma energy_ae : ∀ᵐ z ∂d.diagonal.measure, 0 ≤ d.diagonal.energy z :=
  (d.diagonal.supported closed_cone.measurableSet d.spectral.positive).mono fun _ h => h.1

theorem heat_generator (u y : E) :
    (u,y) ∈ d.hamiltonian.graph ↔
      HasDerivWithinAt (fun s => d.heat s u) (-y) (Ici 0) 0 := by
  let F := d.diagonal
  let f (z : F.X) (t : ℝ) := (damping t (F.energy z) : ℂ) * F.ψ u z
  let g (z : F.X) (t : ℝ) := -(↑(F.energy z) * F.ψ u z) * ↑(damping t (F.energy z))
  have hn : (𝓝[Ici 0 \ {0}] (0 : ℝ)).NeBot := by
    rw [show (Ici (0 : ℝ) \ {0}) = Ioi 0 by ext t; simp [lt_iff_le_and_ne,ne_comm]]
    infer_instance
  have hb (z : F.X) (t : ℝ) : ‖g z t‖ ≤ ‖g z 0‖ := by
    have he : damping 0 (F.energy z) = 1 := by simp [damping]
    simp only [g,he,Complex.ofReal_one,mul_one,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (damping_norm _ _)
  have hd := @PVM.Family.differentiate E _ _ _ _ F (Ici 0) (convex_Ici _) (mem_Ici.mpr le_rfl) hn
    (fun t => d.heat t u) f g (fun t => d.heat_eval t u)
    (d.energy_ae.mono fun _ hz _ ht => damping_derivative hz _ ht)
    (ae_of_all _ fun z t _ => hb z t) (-y)
  rw [d.hamiltonian_diagonal,hd]
  have hg (z : F.X) : g z 0 = -(↑(F.energy z) * F.ψ u z) := by simp [g,damping]
  refine ⟨fun h => ?_,fun h => ?_⟩
  · filter_upwards [h,F.psi_neg y] with z hz he
    rw [hg,he]
    exact congrArg Neg.neg hz
  · filter_upwards [h,F.psi_neg y] with z hz he
    change F.ψ (-y) z = g z 0 at hz
    rw [hg,he] at hz
    exact neg_inj.mp hz

theorem heat_domain (u : E) :
    u ∈ d.hamiltonian.domain ↔ DifferentiableWithinAt ℝ (fun s => d.heat s u) (Ici 0) 0 := by
  rw [LinearPMap.mem_domain_iff]
  refine ⟨fun ⟨y,h⟩ => ((d.heat_generator u y).mp h).differentiableWithinAt,fun h => ?_⟩
  refine ⟨-derivWithin (fun s => d.heat s u) (Ici 0) 0,?_⟩
  rw [d.heat_generator,neg_neg]
  exact h.hasDerivWithinAt

end TensorWightman.QFT.Last.Data
