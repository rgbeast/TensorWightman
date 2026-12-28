module

public import TensorWightman.LocalSpectrum

@[expose] public section

/-!
# Removing a polynomial singularity after smearing

For a family satisfying the distributional Cauchy–Riemann equation,
a common polynomial order of growth on the positive ray gives a
uniform Lipschitz bound on every fixed test. Writing the height as
the square of a new variable allows the induction to use only integer
powers. A spare odd power avoids a logarithmic endpoint.
-/

noncomputable section
open Set Function Filter Topology
open scoped Real

namespace TensorWightman.QFT.BoundaryPowers

variable {I E : Type} {F : I → E → ℝ → ℂ} {D : E → E}

def Equation (F : I → E → ℝ → ℂ) (D : E → E) : Prop :=
  ∀ i f t, 0 < t → HasDerivAt (F i f) (F i (D f) t * Complex.I) t

def Growth (F : I → E → ℝ → ℂ) (N : ℕ) : Prop :=
  ∀ f, ∃ C : ℝ, 0 ≤ C ∧ ∀ i t, 0 < t → t ≤ 1 → ‖F i f t‖ ≤ C / t^N

def OddBound (F : I → E → ℝ → ℂ) (N : ℕ) : Prop :=
  ∀ f, ∃ C : ℝ, 0 ≤ C ∧ ∀ i t, 0 < t → t ≤ 1 → ‖F i f (t^2)‖ ≤ C / t^(2*N+1)

theorem Growth.odd {N : ℕ} (h : Growth F N) : OddBound F N := by
  intro f
  obtain ⟨C,hC,hb⟩ := h f
  refine ⟨C,hC,fun i t ht ht' => ?_⟩
  apply (hb i _ (pow_pos ht _) (pow_le_one₀ (n := 2) ht.le ht')).trans
  rw [← pow_mul,pow_succ]
  exact div_le_div_of_nonneg_left hC (by positivity) (mul_le_of_le_one_right (by positivity) ht')

lemma barrier (C : ℝ) (m : ℕ) {x : ℝ} (hx : 0 < 1 - x) :
    HasDerivAt (fun t : ℝ => C / (1-t)^(m+1)) (C * (m+1:ℕ) / (1-x)^(m+2)) x := by
  have hd := ((hasDerivAt_id' x).const_sub 1).pow (m+1)
  have he := (hasDerivAt_const x C).div hd (pow_ne_zero _ hx.ne')
  convert he using 1
  simp only [Pi.pow_apply,Nat.add_sub_cancel,zero_mul,zero_sub,mul_neg,mul_one,neg_neg]
  rw [div_eq_div_iff (pow_ne_zero _ hx.ne') (pow_ne_zero _ (pow_ne_zero _ hx.ne'))]
  rw [pow_succ _ (m+1),pow_succ _ m]
  ring

lemma Equation.square (h : Equation F D) (i : I) (f : E) {x : ℝ} (hx : 0 < 1 - x) :
    ∃ d : ℂ, HasDerivAt (fun t : ℝ => F i f ((1-t)^2)) d x ∧
      ‖d‖ = (2 * (1-x)) * ‖F i (D f) ((1-x)^2)‖ := by
  have hd := (h i f _ (pow_pos hx 2)).scomp x (((hasDerivAt_id' x).const_sub 1).pow 2)
  refine ⟨_,hd,?_⟩
  rw [norm_smul,norm_mul _ Complex.I,Complex.norm_I,mul_one]
  simp [Real.norm_eq_abs,abs_of_pos hx]

theorem OddBound.drop {N : ℕ} (h : OddBound F (N+1)) (he : Equation F D) :
    OddBound F N := by
  intro f
  obtain ⟨A,hA,ha⟩ := h f
  obtain ⟨B,hB,hb⟩ := h (D f)
  let C := A + 2 * B
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C,hC,fun i s hs hs' => ?_⟩
  let m := 2*N
  let u (x : ℝ) := F i f ((1-x)^2)
  let v (x : ℝ) := C / (1-x)^(m+1)
  have pos {x} (hx : x ∈ Icc 0 (1-s)) : 0 < 1-x := by linarith [hx.2]
  choose d hd hn using fun x (hx : x ∈ Icc 0 (1-s)) => he.square i f (pos hx)
  have hu (x) (hx : x ∈ Icc 0 (1-s)) : HasDerivAt u (deriv u x) x :=
    (hd x hx).differentiableAt.hasDerivAt
  have hv (x) (hx : x ∈ Icc 0 (1-s)) : HasDerivAt v (C * (m+1:ℕ) / (1-x)^(m+2)) x :=
    barrier C m (pos hx)
  have h0 : ‖u 0‖ ≤ v 0 := by
    have e : ‖F i f 1‖ ≤ A := by simpa using! ha i 1 zero_lt_one le_rfl
    simpa [u,v] using! e.trans (show A ≤ C from le_add_of_nonneg_right (by positivity))
  have hb' (x) (hx : x ∈ Ico 0 (1-s)) : ‖deriv u x‖ ≤ C * (m+1:ℕ) / (1-x)^(m+2) := by
    have hxx := Ico_subset_Icc_self hx
    have hp := pos hxx
    rw [(hd x hxx).deriv,hn x hxx]
    apply (mul_le_mul_of_nonneg_left (hb i _ hp (sub_le_self _ hx.1)) (by positivity)).trans
    have e : 2*(N+1)+1 = m+2+1 := by dsimp only [m]; omega
    rw [e,pow_succ _ (m+2),mul_assoc,← div_div]
    have hm : (1:ℝ) ≤ (m+1:ℕ) := Nat.one_le_cast.mpr (by omega)
    have hc : 2*B ≤ C * (m+1:ℕ) :=
      (le_add_of_nonneg_left hA).trans (le_mul_of_one_le_right hC hm)
    have hn' : (1-x) * (B / (1-x)^(m+2) / (1-x)) = B / (1-x)^(m+2) :=
      mul_div_cancel₀ _ hp.ne'
    rw [hn',← mul_div_assoc]
    exact div_le_div_of_nonneg_right hc (by positivity)
  have hf := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := u) (B := v)
    (fun x hx => (hu _ hx).continuousAt.continuousWithinAt)
    (fun x hx => (hu _ (Ico_subset_Icc_self hx)).hasDerivWithinAt) h0
    (fun x hx => (hv _ hx).continuousAt.continuousWithinAt)
    (fun x hx => (hv _ (Ico_subset_Icc_self hx)).hasDerivWithinAt) hb'
    (right_mem_Icc.mpr (sub_nonneg.mpr hs'))
  simpa only [u,v,sub_sub_cancel,m] using! hf

lemma OddBound.one {N : ℕ} (h : OddBound F N) (he : Equation F D) :
    OddBound F 0 := by
  induction N with
  | zero => exact h
  | succ n ih => exact ih (h.drop he)

theorem Growth.bounded {N : ℕ} (h : Growth F N) (he : Equation F D) :
    Growth F 0 := by
  have k := h.odd.one he
  intro f
  obtain ⟨A,hA,ha⟩ := k f
  obtain ⟨B,hB,hb⟩ := k (D f)
  refine ⟨A + 2*B,by positivity,fun i s hs hs' => ?_⟩
  rw [pow_zero,div_one]
  have ha' : ‖F i f 1‖ ≤ A := by simpa using! ha i 1 zero_lt_one le_rfl
  let r := Real.sqrt s
  have hr : 0 < r := Real.sqrt_pos.mpr hs
  have hr' : r ≤ 1 := Real.sqrt_le_one.mpr hs'
  let u (x : ℝ) := F i f ((1-x)^2)
  have pos {x} (hx : x ∈ Icc 0 (1-r)) : 0 < 1-x := by linarith [hx.2]
  choose d hd hn using fun x (hx : x ∈ Icc 0 (1-r)) => he.square i f (pos hx)
  have hu (x) (hx : x ∈ Icc 0 (1-r)) :
      HasDerivWithinAt u (deriv u x) (Icc 0 (1-r)) x :=
    (hd x hx).differentiableAt.hasDerivAt.hasDerivWithinAt
  have hb' (x) (hx : x ∈ Ico 0 (1-r)) : ‖deriv u x‖ ≤ 2*B := by
    have hxx := Ico_subset_Icc_self hx
    have hp := pos hxx
    rw [(hd x hxx).deriv,hn x hxx]
    apply (mul_le_mul_of_nonneg_left (hb i _ hp (sub_le_self _ hx.1)) (by positivity)).trans
    simp only [mul_zero,zero_add,pow_one,mul_assoc,mul_div_cancel₀ _ hp.ne']
    exact le_rfl
  have hf := norm_image_sub_le_of_norm_deriv_le_segment' hu hb' (1-r)
    (right_mem_Icc.mpr (sub_nonneg.mpr hr'))
  simp only [u,sub_sub_cancel,sub_zero,r,Real.sq_sqrt hs.le,one_pow] at hf
  have hl := hf.trans (mul_le_of_le_one_right (by positivity) (sub_le_self _ hr.le))
  have hlast := norm_add_le (F i f s - F i f 1) (F i f 1)
  rw [sub_add_cancel] at hlast
  exact hlast.trans ((add_le_add hl ha').trans_eq (add_comm _ _))

theorem Growth.lipschitz {N : ℕ} (h : Growth F N) (he : Equation F D) (f : E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ s ∈ Ioc (0:ℝ) 1, ∀ t ∈ Ioc (0:ℝ) 1,
      dist (F i f t) (F i f s) ≤ C * dist t s := by
  obtain ⟨C,hC,hb⟩ := h.bounded he (D f)
  refine ⟨C,hC,fun i s hs t ht => ?_⟩
  rw [dist_eq_norm,dist_eq_norm]
  have hd (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) :=
    (he i f x hx.1).hasDerivWithinAt (s := Ioc (0:ℝ) 1)
  have hk (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) : ‖F i (D f) x * Complex.I‖ ≤ C := by
    rw [norm_mul,Complex.norm_I,mul_one]
    simpa using! hb i x hx.1 hx.2
  exact (convex_Ioc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd hk hs ht

lemma small_heights : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioc (0:ℝ) 1 :=
  eventually_mem_nhdsWithin.and ((eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)

theorem Growth.limits {N : ℕ} (h : Growth F N) (he : Equation F D) (i : I) (f : E) :
    ∃ z, Tendsto (F i f) (𝓝[>] 0) (𝓝 z) := by
  obtain ⟨C,_,hc⟩ := h.lipschitz he f
  rw [← cauchy_map_iff_exists_tendsto,cauchy_map_iff',tendsto_uniformity_iff_dist_tendsto_zero]
  let L := 𝓝[>] (0:ℝ)
  have ht : Tendsto (fun p : ℝ × ℝ => C * dist p.1 p.2) (L ×ˢ L) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => t) L (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using! ((h0.comp (tendsto_fst (g := L))).dist (h0.comp tendsto_snd)).const_mul C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => dist_nonneg)
  filter_upwards [tendsto_fst.eventually small_heights,tendsto_snd.eventually small_heights]
    with p hx hy
  exact hc i _ hy _ hx

/-- An error estimate on a fixed test that is uniform over the family. -/
theorem Growth.error {N : ℕ} (h : Growth F N) (he : Equation F D) (f : E)
    {b : I → ℂ} (hw : ∀ i, Tendsto (F i f) (𝓝[>] 0) (𝓝 (b i))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i t, 0 < t → t ≤ 1 → ‖F i f t - b i‖ ≤ C * t := by
  obtain ⟨C,hC,hb⟩ := h.lipschitz he f
  refine ⟨C,hC,fun i t ht ht' => ?_⟩
  have hi : Tendsto (fun s : ℝ => C * dist t s) (𝓝[>] 0) (𝓝 (C * t)) := by
    have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa [Real.norm_of_nonneg ht.le] using!
      ((tendsto_const_nhds (x := t)).dist h0).const_mul C
  rw [← dist_eq_norm]
  exact le_of_tendsto_of_tendsto (tendsto_const_nhds.dist (hw i)) hi
    (small_heights.mono fun _ hs => hb i _ hs _ ⟨ht,ht'⟩)

end TensorWightman.QFT.BoundaryPowers
