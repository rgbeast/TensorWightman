module

public import TensorWightman.PositiveTime
public import TensorWightman.MassBand
public import TensorWightman.OperatorSymmetry

@[expose] public section

/-!
# The spectrum condition from just one positive generator

For a unitary Poincaré representation with continuous translation
orbits, nonnegativity of the time generator on its derivative domain
implies the full forward-cone spectrum condition. The reverse direction
also holds. There is no vacuum, field or cluster hypothesis in this part.
-/

noncomputable section
open Function Set Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate ENNReal

namespace TensorWightman.QFT
open Profile Pairing

lemma boosted_nonnegative (p : Four) (hp : ∀ b, 0 ≤ (boost b p).1) : future p := by
  have he : 0 ≤ p.1 := by simpa only [zero_boost] using! hp 0
  refine ⟨he,?_⟩
  by_contra! h
  let m := Real.sqrt (-mink p p)
  have hm : 0 < m := Real.sqrt_pos.mpr (neg_pos.mpr h)
  let b := m⁻¹ • p.2
  have hb : m • b = p.2 := smul_inv_smul₀ hm.ne' _
  have hd : dot b p.2 = m * dot b b := by
    conv_lhs => rw [← hb,dot_scale']
  have hs : dot p.2 p.2 = m * (m * dot b b) := by
    conv_lhs => rw [← hb,dot_scal,dot_scale']
  have hq : m^2 = -mink p p := Real.sq_sqrt (neg_nonneg.mpr h.le)
  rw [mink,hs] at hq
  have hg := γ_sq b
  have hu : (γ b * p.1)^2 = (m * dot b b)^2 - m^2 := by
    linear_combination p.1^2 * hg + (1 + dot b b) * hq
  have hv : m * dot b b ≤ γ b * p.1 := by
    rw [← hd]
    exact sub_nonneg.mp (hp b)
  have hw := pow_le_pow_left₀ (mul_nonneg hm.le (Spectrum.sq_nonneg b)) hv 2
  rw [hu] at hw
  exact not_le_of_gt (sub_lt_self _ (sq_pos_of_pos hm)) hw

namespace Last
open Bochner

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {J : Joint E}

namespace Joint

theorem positive_energy (h : ∀ u, Law M u (J.diagonal u)) (hp : M.action.PositiveTime) :
    J.projection futureSetᶜ = 0 := by
  let F := J.pvm.cyclic.some
  have hc : M.action.Represents J.pvm.μ :=
    fun v q => (fourier _ q).trans (h v (pos q))
  have he (p : H4) (hs : p ∈ J.support) : 0 ≤ p 3 := by
    by_contra! ha
    let a := p 3 - 1
    have ha' : a < p 3 := sub_lt_self _ zero_lt_one
    have hz := F.negative_zero hc hp (ha'.trans ha)
    exact hs _ ((PVM.Family.negative_open a).preimage mom.continuous)
      (show mom p ∈ PVM.Family.negativeInterval a from ⟨ha',ha⟩) hz
  rw [J.supported_iff future_closed]
  intro p hs
  apply (mom_future p).mp
  apply boosted_nonnegative
  intro b
  let a := proper (frame b)
  let g := M.coordinates.symm (a,0)
  have hg : (M.coordinates g).1 = a := congrArg Prod.fst (M.coordinates.apply_symm_apply _)
  have hh := J.supported_map _ _ (J.covariance h g) hs
  rw [hg] at hh
  rw [← dual_boost_apply]
  exact he _ hh

theorem positive_iff (h : ∀ u, Law M u (J.diagonal u)) :
    J.projection futureSetᶜ = 0 ↔ M.action.PositiveTime := by
  refine ⟨fun hp => ?_,positive_energy h⟩
  let F := J.pvm.cyclic.some
  have hc : M.action.Represents J.pvm.μ :=
    fun v q => (fourier _ q).trans (h v (pos q))
  have hs : J.pvm.P coneᶜ = 0 := by
    change J.projection (mom ⁻¹' coneᶜ) = 0
    rwa [show mom ⁻¹' coneᶜ = futureSetᶜ from Set.ext fun p => not_congr (mom_future p)]
  apply F.positive_of_supported hc
  exact (F.supported closed_cone.measurableSet hs).mono fun _ hx => hx.1

end Joint

theorem Motion.spectrum_iff (hr : ∀ u, Regular M u) :
    (∀ v, SpectralZero (fun x => ⟪v,M.shift x v⟫_ℂ) futureSetᶜ) ↔
    ∀ u y, HasDerivAt (fun t : ℝ => M.shift (pos (t,0)) u) (Complex.I • y) 0 →
      0 ≤ (⟪u,y⟫_ℂ).re := by
  change _ ↔ M.action.PositiveTime
  rw [← Joint.positive_iff (M := M) (J := (laws hr).joint) (laws hr).law]
  simp_rw [Cluster.absent future_closed.isOpen_compl hr]
  exact ⟨fun h => ContinuousLinearMap.ext h,fun he v => DFunLike.congr_fun he v⟩

end Last
end TensorWightman.QFT
