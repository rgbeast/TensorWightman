module

public import TensorWightman.Poincare

@[expose] public section

open scoped ContDiff

/-! Tensor products, Fourier series and joint continuity estimates. -/
section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Tests
open Schwartz (S)
open SchwartzIntegral Profile
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

lemma comp_le (L : X →L[ℝ] Y) (hl : ‖L‖ ≤ 1) (f : Y → ℂ) (hf : ContDiff ℝ ∞ f)
    (x : X) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ j f (L x)‖ := by
  rw [L.iteratedFDeriv_comp_right hf x (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (n := _) (norm_nonneg _) hl)

lemma weight (f : S X) (g : S Y) (p : X × Y) (k i j : ℕ) :
    ‖p‖^k * (‖iteratedFDeriv ℝ i f p.1‖ * ‖iteratedFDeriv ℝ j g p.2‖) ≤
      sn k i f * sn 0 j g + sn 0 i f * sn k j g := by
  have hf := SchwartzMap.le_seminorm ℂ 0 i f p.1
  have hg := SchwartzMap.le_seminorm ℂ 0 j g p.2
  simp only [pow_zero,one_mul] at hf hg
  rw [Prod.norm_def]
  rcases le_total ‖p.1‖ ‖p.2‖ with h|h
  · rw [max_eq_right h,mul_left_comm]
    exact (mul_le_mul hf (SchwartzMap.le_seminorm ℂ k j g p.2) (by positivity)
      (apply_nonneg _ _)).trans (le_add_of_nonneg_left (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _)))
  · rw [max_eq_left h,← mul_assoc]
    exact (mul_le_mul (SchwartzMap.le_seminorm ℂ k i f p.1) hg (norm_nonneg _)
      (apply_nonneg _ _)).trans (le_add_of_nonneg_right (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _)))

def tensorBound (f : S X) (g : S Y) (k j : ℕ) :=
  ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) *
      (sn k i f * sn 0 (j-i) g + sn 0 i f * sn k (j-i) g)

lemma tensor_jet (f : S X) (g : S Y) (k j : ℕ) (p : X × Y) :
    ‖p‖^k * ‖iteratedFDeriv ℝ j (fun q : X × Y => f q.1 * g q.2) p‖ ≤ tensorBound f g k j := by
    unfold tensorBound
    let l := ContinuousLinearMap.fst ℝ X Y
    let r := ContinuousLinearMap.snd ℝ X Y
    have hl : ‖l‖ ≤ 1 := l.opNorm_le_bound zero_le_one (fun z => by simpa using! norm_fst_le z)
    have hr : ‖r‖ ≤ 1 := r.opNorm_le_bound zero_le_one (fun z => by simpa using! norm_snd_le z)
    apply (mul_le_mul_of_nonneg_left
      (norm_iteratedFDeriv_mul_le (f.smooth'.comp l.contDiff) (g.smooth'.comp r.contDiff) p
        (n := j) (by simp)) (by positivity)).trans
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_assoc (j.choose i : ℝ),mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (comp_le _ hl _ f.smooth' _ _) (comp_le _ hr _ g.smooth' _ _)
        (norm_nonneg _) (norm_nonneg _)) (by positivity)) (weight f g p k i (j-i))

def tensor (f : S X) (g : S Y) : S (X × Y) where
  toFun p := f p.1 * g p.2
  smooth' := (f.smooth'.comp contDiff_fst).mul (g.smooth'.comp contDiff_snd)
  decay' k j := by
    exact ⟨tensorBound f g k j,tensor_jet f g k j⟩

@[simp] lemma tensor_apply (f : S X) (g : S Y) (p : X × Y) :
    tensor f g p = f p.1 * g p.2 := rfl

lemma translate_jet (F : X → ℂ) (hF : ContDiff ℝ ∞ F) (x : X) (j : ℕ) :
    iteratedFDeriv ℝ j (fun z => F (x+z)) = fun z => iteratedFDeriv ℝ j F (x+z) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iteratedFDeriv_succ_eq_comp_left,ih,iteratedFDeriv_succ_eq_comp_left]
    funext z
    have ha := (hasFDerivAt_id (𝕜 := ℝ) z).const_add x
    have hb := ((hF.differentiable_iteratedFDeriv (m := j) (mod_cast ENat.natCast_lt_top j) (x+z)).hasFDerivAt).comp z ha
    exact congrArg _ hb.fderiv

lemma restrict_jet (F : X × Y → ℂ) (hF : ContDiff ℝ ∞ F) (x : X) (y : Y) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun z => F (x,z)) y‖ ≤ ‖iteratedFDeriv ℝ j F (x,y)‖ := by
  let T := ContinuousLinearMap.inr ℝ X Y
  have h : ‖T‖ ≤ 1 := by
    apply T.opNorm_le_bound zero_le_one
    intro z
    change ‖((0:X),z)‖ ≤ _
    simp [Prod.norm_def]
  have he := comp_le T h (fun z => F ((x,(0:Y)) + z)) (hF.comp (contDiff_const.add contDiff_id)) y j
  rw [translate_jet F hF] at he
  have ht (z : Y) : ((x,(0:Y))+T z) = (x,z) := by simp [T]
  simpa only [comp_def,ht] using! he

def slice (F : S (X × Y)) (x : X) : S Y where
  toFun y := F (x,y)
  smooth' := F.smooth'.comp (contDiff_const.prodMk contDiff_id)
  decay' k j := by
    refine ⟨sn k j F,fun y =>
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le (x,y)) _)
        (restrict_jet F F.smooth' x y j) (norm_nonneg _) (by positivity)).trans ?_⟩
    exact SchwartzMap.le_seminorm ℂ k j F (x,y)

lemma slice_bound (F : S (X × Y)) (x : X) (k j a : ℕ) :
    ‖x‖^a * sn k j (slice F x) ≤ sn (a+k) j F := by
  rcases (pow_nonneg (norm_nonneg x) a).eq_or_lt with h|h
  · rw [← h,zero_mul]; exact apply_nonneg _ _
  rw [mul_comm,← le_div_iff₀ h]
  apply SchwartzMap.seminorm_le_bound ℂ _ _ _ (div_nonneg (apply_nonneg _ _) h.le)
  intro y
  rw [le_div_iff₀ h,mul_comm,← mul_assoc]
  apply le_trans _ (SchwartzMap.le_seminorm ℂ (a+k) j F (x,y))
  rw [pow_add]
  exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le (x,y)) _)
    (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le (x,y)) _) (by positivity) (by positivity))
    (restrict_jet F F.smooth' x y j) (norm_nonneg _) (by positivity)

lemma restrict_diff (F : S (X × Y)) (x x' : X) (y : Y) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (slice F x - slice F x' : S Y) y‖ ≤
    ‖iteratedFDeriv ℝ j F (x,y) - iteratedFDeriv ℝ j F (x',y)‖ := by
  let T := ContinuousLinearMap.inr ℝ X Y
  have h : ‖T‖ ≤ 1 := by
    apply T.opNorm_le_bound zero_le_one
    intro z
    change ‖((0:X),z)‖ ≤ _
    simp [Prod.norm_def]
  let A (u : X) (v : X × Y) := F ((u,0) + v)
  have ha (u : X) : ContDiff ℝ ∞ (A u) := F.smooth'.comp (contDiff_const.add contDiff_id)
  have he := comp_le T h _ ((ha x).add ((ha x').const_smul (-1:ℂ))) y j
  change ‖iteratedFDeriv ℝ j ((A x + (-1:ℂ) • A x') ∘ T) y‖ ≤ ‖iteratedFDeriv ℝ j (A x + (-1:ℂ) • A x') (T y)‖ at he
  rw [iteratedFDeriv_add_apply (g := (-1:ℂ) • A x') ((ha x).of_le (by simp) |>.contDiffAt) (((ha x').const_smul (-1:ℂ)).of_le (by simp) |>.contDiffAt),
    iteratedFDeriv_const_smul_apply ((ha x').of_le (by simp) |>.contDiffAt)] at he
  have ht (u : X) (z : Y) : ((u,(0:Y))+T z) = (u,z) := by simp [T]
  have hh : (A x + (-1:ℂ) • A x') ∘ T = ⇑(slice F x - slice F x' : S Y) := by
    funext z
    simp only [comp_apply,Pi.sub_apply,A,ht,neg_one_smul,← sub_eq_add_neg]
    rfl
  rw [hh] at he
  simpa only [A,translate_jet F F.smooth',ht,neg_one_smul,← sub_eq_add_neg] using! he

lemma slice_diff (F : S (X × Y)) (x x' : X) (k j : ℕ) :
    sn k j (slice F x - slice F x') ≤ sn k (j+1) F * ‖x-x'‖ := by
  apply SchwartzMap.seminorm_le_bound ℂ _ _ _ (mul_nonneg (apply_nonneg _ _) (norm_nonneg _))
  intro y
  rcases (pow_nonneg (norm_nonneg y) k).eq_or_lt with h|h
  · rw [← h,zero_mul]; exact mul_nonneg (apply_nonneg _ _) (norm_nonneg _)
  apply (mul_le_mul_of_nonneg_left (restrict_diff F x x' y j) h.le).trans
  have hc : Convex ℝ ((univ : Set X) ×ˢ ({y} : Set Y)) := convex_univ.prod (convex_singleton _)
  have hb : ∀ z ∈ ((univ : Set X) ×ˢ ({y} : Set Y)),
      ‖fderiv ℝ (iteratedFDeriv ℝ j F) z‖ ≤ sn k (j+1) F / ‖y‖^k := by
    rintro ⟨z,w⟩ ⟨_,hw⟩
    obtain rfl : w = y := hw
    rw [norm_fderiv_iteratedFDeriv,le_div_iff₀ h,mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le (z,w)) _) (norm_nonneg _))
      (SchwartzMap.le_seminorm ℂ k (j+1) F _)
  have hv := hc.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => F.smooth'.differentiable_iteratedFDeriv (m := j) (mod_cast ENat.natCast_lt_top j) z)
    hb (x := (x',y)) (y := (x,y)) (by simp) (by simp)
  rw [mul_comm,← le_div_iff₀ h]
  simpa [Prod.norm_def,div_mul_eq_mul_div] using! hv

theorem continuous_slice (F : S (X × Y)) : Continuous (slice F) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  apply ((schwartz_withSeminorms ℂ Y ℂ).tendsto_nhds _ _).mpr
  rintro ⟨k,j⟩ ε hε
  have ht : Tendsto (fun v => sn k (j+1) F * ‖v-u‖) (𝓝 u) (𝓝 0) := by
    simpa using! ((continuous_const (y := sn k (j+1) F)).mul
      (continuous_id.sub (continuous_const (y := u))).norm).tendsto u
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with v hv
  exact (slice_diff F v u k j).trans_lt hv

def atSlice (x : X) : S (X × Y) →L[ℂ] S Y where
  toFun f := slice f x
  map_add' _ _ := SchwartzMap.ext (fun _ => rfl)
  map_smul' _ _ := SchwartzMap.ext (fun _ => rfl)
  cont := by
    apply continuous_iff_continuousAt.mpr
    intro f
    apply ((schwartz_withSeminorms ℂ Y ℂ).tendsto_nhds _ _).mpr
    rintro ⟨k,j⟩ ε hε
    have ht := (schwartz_withSeminorms ℂ (X × Y) ℂ).tendsto_nhds _ _ |>.mp
      (tendsto_id (x := 𝓝 f)) (k,j) ε hε
    filter_upwards [ht] with g hg
    have he : slice g x - slice f x = slice (g-f) x := SchwartzMap.ext fun _ => rfl
    change sn k j (slice g x - slice f x) < ε
    rw [he]
    have h := slice_bound (g-f) x k j 0
    simp only [pow_zero,one_mul,zero_add] at h
    exact h.trans_lt hg

end TensorWightman.QFT.Tests
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Tests
open Schwartz (S)
open SchwartzIntegral Profile
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

abbrev Orders := Finset (ℕ × ℕ)
def cap (s : Orders) : Seminorm ℂ (S X) := s.sup (schwartzSeminormFamily ℂ X ℂ)

structure Pairing (X Y E : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℂ E] where
  A : S X →ₗ[ℂ] S Y →L[ℂ] E
  first : ∀ g, Continuous (fun f => A f g)

namespace Pairing
variable (B : Pairing X Y E)
theorem joint : Continuous (fun xy : S X × S Y => B.A xy.1 xy.2) :=
  Products.joint (A := fun f g => B.A f g)
    (fun f f' y => by simp) B.first (fun _ => (B.A _).continuous)

theorem local_bound :
    ∃ s t : Orders, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ f g, cap s f < a → cap t g < b →
      ‖B.A f g‖ ≤ 1 := by
  have h : {p : S X × S Y | ‖B.A p.1 p.2‖ < 1} ∈ 𝓝 (0,0) :=
    B.joint.norm.continuousAt.preimage_mem_nhds (gt_mem_nhds (by simp))
  obtain ⟨U,hU,V,hV,hs⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨⟨s,a⟩,ha,hu⟩ := (schwartz_withSeminorms ℂ X ℂ).hasBasis_zero_ball.mem_iff.mp hU
  obtain ⟨⟨t,b⟩,hb,hv⟩ := (schwartz_withSeminorms ℂ Y ℂ).hasBasis_zero_ball.mem_iff.mp hV
  exact ⟨s,t,a,b,ha,hb,fun f g hf hg => le_of_lt
    (show ‖B.A f g‖ < 1 from hs (mk_mem_prod (hu ((Seminorm.mem_ball_zero _).mpr hf))
      (hv ((Seminorm.mem_ball_zero _).mpr hg))))⟩

lemma scaled {s : Orders} {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) (f : S X) :
    cap s (((a / (cap s f + ε) : ℝ) : ℂ) • f) < a := by
  rw [map_smul_eq_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  nlinarith

theorem bound : ∃ s t : Orders, ∃ C : ℝ, 0 ≤ C ∧
    ∀ f g, ‖B.A f g‖ ≤ C * cap s f * cap t g := by
  obtain ⟨s,t,a,b,ha,hb,h⟩ := B.local_bound
  refine ⟨s,t,(a*b)⁻¹,by positivity,fun f g => ?_⟩
  have ht : Tendsto (fun ε => (a*b)⁻¹ * (cap s f + ε) * (cap t g + ε)) (𝓝[>] 0)
      (𝓝 ((a*b)⁻¹ * cap s f * cap t g)) := by
    simpa using! (show Continuous (fun ε => (a*b)⁻¹ * (cap s f + ε) * (cap t g + ε))
      by fun_prop).continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε he
  change 0 < ε at he
  have hi := h _ _ (scaled ha he f) (scaled hb he g)
  rw [_root_.map_smul B.A,smul_apply,_root_.map_smul,norm_smul,norm_smul,
    Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity),← mul_assoc,div_mul_div_comm,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity),one_mul] at hi
  rw [mul_assoc,le_inv_mul_iff₀ (by positivity)]
  exact hi

end Pairing

lemma slice_cap (s : Orders) (F : S (X × Y)) (x : X) (a : ℕ) :
    ‖x‖^a * cap s (slice F x) ≤ cap (s.image (fun i => (a+i.1,i.2))) F := by
  rcases (pow_nonneg (norm_nonneg x) a).eq_or_lt with h|h
  · rw [← h,zero_mul]; exact apply_nonneg _ _
  rw [mul_comm,← le_div_iff₀ h]
  apply Seminorm.finset_sup_apply_le (div_nonneg (apply_nonneg _ _) h.le)
  intro i hi
  rw [le_div_iff₀ h,mul_comm]
  exact (slice_bound F x i.1 i.2 a).trans
    (Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ _ ℂ)
      (Finset.mem_image_of_mem (fun i : ℕ × ℕ => (a+i.1,i.2)) hi)) F)

lemma mono {s t : Orders} (h : s ⊆ t) (f : S X) : cap s f ≤ cap t f := by
  apply Seminorm.finset_sup_apply_le (apply_nonneg _ _)
  intro i hi
  exact Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ _ ℂ) (h hi)) f

lemma clm {L : S X →ₗ[ℂ] E} (s : Orders) (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ f, ‖L f‖ ≤ C * cap s f) : Continuous L := by
  exact WithSeminorms.continuous_normedSpace_rng E (schwartz_withSeminorms ℂ X ℂ)
    L ⟨s,⟨C,hc⟩,h⟩

open Modulation Growth
open Residual (waves waves_re)

def degree (s : Orders) := s.sup (fun i => i.1 + 1 + i.2)
def front (f : Test) {r : ℝ} (hr : 1 ≤ r) :=
  shift (K := waves Corr.freq) (waves_re Corr.freq) (inflate f hr)

lemma budget_bound (f : Test) {r : ℝ} (hr : 1 ≤ r) (k j : ℕ) :
    budget (inflate f hr) k j ≤ r^(k+1) * budget f k j := by
  unfold budget
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h (k j : ℕ) : sn k j (inflate f hr) ≤ r^k * sn k j f :=
    SchwartzMap.seminorm_le_bound ℂ _ _ _ (by positivity) (estimate f hr k j)
  rw [Boundary.cost,Boundary.cost,mul_add]
  exact add_le_add ((h k _).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hr (Nat.le_succ k)) (apply_nonneg _ _))) (h _ _)

lemma pow_lesser (a : ℝ) (ha : 0 ≤ a) {k K : ℕ} (hk : k ≤ K) :
    1 + a^k ≤ 2 * (1 + a^K) := by
  rcases le_total a 1 with h|h
  · nlinarith [pow_nonneg ha K,pow_le_one₀ (n := k) ha h]
  nlinarith [pow_le_pow_right₀ h hk,pow_nonneg ha k]

lemma front_bound (s : Orders) (f : Test) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ} (hr : 1 ≤ r) (v : H4),
      cap s (front f hr v) ≤ C * r^(degree s) * (1+‖v‖^(degree s)) := by
  let D (i : ℕ × ℕ) := (1 + ‖waves Corr.freq‖)^i.2 * budget f i.1 i.2 * 2
  have hd (i : ℕ × ℕ) : 0 ≤ D i :=
    mul_nonneg (mul_nonneg (by positivity) (budget_nonneg _ _ _)) (by norm_num)
  have hn : 0 ≤ ∑ i ∈ s, D i := Finset.sum_nonneg (fun i _ => hd i)
  refine ⟨_,hn,fun {r} hr v => ?_⟩
  apply Seminorm.finset_sup_apply_le (by positivity)
  intro i hi
  have hk : i.1 + 1 + i.2 ≤ degree s := Finset.le_sup (f := fun i => i.1+1+i.2) hi
  apply (shift_bound (K := waves Corr.freq) (waves_re Corr.freq) (inflate f hr) i.1 i.2 v).trans
  have hb := (budget_bound f hr i.1 i.2).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hr (show i.1+1 ≤ degree s by omega)) (budget_nonneg _ _ _))
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity))
    (pow_lesser _ (norm_nonneg v) (show i.2 ≤ degree s by omega)) (by positivity)
    (mul_nonneg (by positivity) (mul_nonneg (by positivity) (budget_nonneg _ _ _))))
  have hh := Finset.single_le_sum (f := D) (fun j _ => hd j) hi
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (pow_nonneg (zero_le_one.trans hr) (degree s))) (by positivity))
  exact le_of_eq (by dsimp only [D]; ring)

def more (s : Orders) (a : ℕ) := s.image (fun i => (a+i.1,i.2))

lemma pay (s : Orders) (F : S (X × Y)) (x : X) (a k : ℕ) :
    ‖x‖^a * ((1+‖x‖^k) * cap s (slice F x)) ≤
      2 * cap (more s a ∪ more s (a+k)) F := by
  rw [add_mul,one_mul,mul_add,← mul_assoc,← pow_add,two_mul]
  exact add_le_add ((slice_cap s F x a).trans (mono Finset.subset_union_left _))
    ((slice_cap s F x (a+k)).trans (mono Finset.subset_union_right _))

end TensorWightman.QFT.Tests
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Tests
open Schwartz (S)
open SchwartzIntegral Profile
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
open Modulation Growth
open Residual (waves waves_re)
open Corr (forward fromMom SpaceTest)
namespace Pairing
variable (B : Pairing Four Y E)

abbrev Joint (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] := S (H4 × Y)
abbrev power := (volume : Measure H4).integrablePower
def integrand (f : Test) {r : ℝ} (hr : 1 ≤ r) (F : Joint Y) (v : H4) :=
  B.A (front f hr v) (slice F v)

omit [CompleteSpace E] in
lemma integrand_cont (f : Test) {r : ℝ} (hr : 1 ≤ r) (F : Joint Y) :
    Continuous (B.integrand f hr F) :=
  B.joint.comp ((shift_continuous (K := waves Corr.freq) (waves_re Corr.freq) _).prodMk
    (continuous_slice F))

def order : ℕ := degree B.bound.choose

omit [CompleteSpace E] in
lemma estimate (f : Test) :
    ∃ t : Orders, ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ} (hr : 1 ≤ r) (F : Joint Y) (v : H4) (a : ℕ),
      ‖v‖^a * ‖B.integrand f hr F v‖ ≤
        C * r^B.order * cap (more t a ∪ more t (a+B.order)) F := by
  obtain ⟨t,c,hc,hh⟩ := B.bound.choose_spec
  obtain ⟨C,hC,ht⟩ := front_bound B.bound.choose f
  refine ⟨t,c*C*2,by positivity,fun {r} hr F v a => ?_⟩
  apply (mul_le_mul_of_nonneg_left ((hh _ _).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ht hr v) hc)
      (apply_nonneg _ _))) (by positivity)).trans
  have he := mul_le_mul_of_nonneg_left (pay t F v a B.order)
    (show 0 ≤ c*C*r^B.order by positivity)
  change ‖v‖ ^ a * (c * (C * r^B.order * (1+‖v‖^B.order)) * cap t (slice F v)) ≤ _
  linarith only [he]

def cost (t : Orders) (k : ℕ) :=
  (more t 0 ∪ more t (0+k)) ∪ (more t (0+power) ∪ more t (0+power+k))

omit [CompleteSpace E] in
theorem uniform (f : Test) :
    ∃ s : Orders, ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ} (hr : 1 ≤ r) (F : Joint Y) (v : H4),
      ‖B.integrand f hr F v‖ ≤ C*r^B.order*cap s F ∧
      ‖v‖^(0 + power) * ‖B.integrand f hr F v‖ ≤ C*r^B.order*cap s F := by
  obtain ⟨t,C,hC,h⟩ := B.estimate f
  refine ⟨cost t B.order,C,hC,fun {r} hr F v => ?_⟩
  have h0 := h hr F v 0
  rw [pow_zero,one_mul] at h0
  exact ⟨h0.trans (mul_le_mul_of_nonneg_left (mono Finset.subset_union_left _) (by positivity)),
    (h hr F v _).trans (mul_le_mul_of_nonneg_left (mono Finset.subset_union_right _) (by positivity))⟩

omit [CompleteSpace E] in
lemma int (f : Test) {r : ℝ} (hr : 1 ≤ r) (F : Joint Y) :
    Integrable (B.integrand f hr F) volume := by
  obtain ⟨s,C,_,h⟩ := B.uniform f
  have hm : AEStronglyMeasurable (B.integrand f hr F) volume :=
    (B.integrand_cont f hr F).aestronglyMeasurable
  have hh := integrable_of_le_of_pow_mul_le (k := 0)
    (fun x => (h hr F x).1) (fun x => (h hr F x).2) hm
  rw [← integrable_norm_iff hm]
  simpa using! hh

variable [NormedSpace ℝ E]
def integralMap (f : Test) {r : ℝ} (hr : 1 ≤ r) : Joint Y →ₗ[ℂ] E where
  toFun F := ∫ v, B.integrand f hr F v
  map_add' F G := by
    rw [← integral_add (B.int f hr F) (B.int f hr G)]
    apply integral_congr_ae
    filter_upwards with v
    change B.A _ (atSlice v (F+G)) = B.A _ (atSlice v F) + B.A _ (atSlice v G)
    rw [map_add,map_add]
  map_smul' c F := by
    rw [RingHom.id_apply,← integral_smul]
    apply integral_congr_ae
    filter_upwards with v
    change B.A _ (atSlice v (c • F)) = c • B.A _ (atSlice v F)
    rw [_root_.map_smul,_root_.map_smul]

def constant := 2 ^ power * ∫ x : H4, (1 + ‖x‖) ^ (- (power : ℝ))

omit [CompleteSpace E] in
lemma norm_estimate (f : Test) :
    ∃ t : Orders, ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ} (hr : 1 ≤ r) (F : Joint Y),
      ‖B.integralMap f hr F‖ ≤ C*r^B.order*cap t F := by
  obtain ⟨t,C,hC,h⟩ := B.uniform f
  have hc : 0 ≤ constant := mul_nonneg (by positivity) (integral_nonneg (fun _ => by positivity))
  refine ⟨t,constant*2*C,by positivity,fun {r} hr F => ?_⟩
  have hh := integral_pow_mul_le_of_le_of_pow_mul_le (k := 0) (μ := volume)
    (fun x => (h hr F x).1) (fun x => (h hr F x).2)
  simp only [pow_zero,one_mul] at hh
  refine (norm_integral_le_integral_norm _).trans (hh.trans ?_)
  change constant * (C*r^B.order*cap t F + C*r^B.order*cap t F) ≤ _
  exact le_of_eq (by ring)

def panel (f : Test) {r : ℝ} (hr : 1 ≤ r) : Joint Y →L[ℂ] E where
  toLinearMap := B.integralMap f hr
  cont := by
    obtain ⟨t,C,hC,h⟩ := B.norm_estimate f
    exact clm t (C*r^B.order) (by positivity) (h hr)

def applySecond (g : S Y) : Test →L[ℂ] E where
  toFun f := B.A f g
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  cont := B.first g

omit [CompleteSpace E] [NormedSpace ℝ E] in
lemma recover (φ : Test) {r : ℝ} (hr : 1 ≤ r) (f : SpaceTest) :
    (summable (K := waves Corr.freq) (waves_re Corr.freq) f (inflate φ hr) volume).test =
      product (forward f) (inflate φ hr) := by
  apply SchwartzMap.ext
  intro p
  have he : (∫ v : H4, f v * Complex.exp (waves Corr.freq v p)) = forward f p := by
    change _ = (FourierTransform.fourierCLE ℂ (SchwartzMap _ ℂ)).symm f (Corr.freq p)
    rw [FourierTransform.fourierCLE_symm_apply,SchwartzMap.fourierInv_coe,Real.fourierInv_eq']
    apply integral_congr_ae
    filter_upwards with v
    rw [Residual.waves_apply,smul_eq_mul,mul_comm]
  rw [product_apply,← he,← integral_mul_const]
  change (∫ v : H4, (f v • front φ hr v) p) = _
  apply integral_congr_ae
  filter_upwards with v
  rw [smul_apply,smul_eq_mul,mul_assoc]
  rfl

theorem panel_tensor (φ : Test) {r : ℝ} (hr : 1 ≤ r) (f : SpaceTest) (g : S Y) :
    B.panel φ hr (tensor f g) = B.A (product (forward f) (inflate φ hr)) g := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  change L (∫ v, B.integrand φ hr (tensor f g) v) =
    (L.comp (B.applySecond g)) (product (forward f) (inflate φ hr))
  rw [← L.integral_comp_comm (B.int φ hr (tensor f g)),← recover,interchange]
  apply integral_congr_ae
  filter_upwards with v
  have hv : slice (tensor f g) v = f v • g := SchwartzMap.ext (fun _ => rfl)
  rw [integrand,hv,_root_.map_smul,ContinuousLinearMap.comp_apply]
  change _ = L (B.A (f v • front φ hr v) g)
  rw [_root_.map_smul B.A,smul_apply]

end Pairing
end TensorWightman.QFT.Tests
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Tests
open Schwartz (S)
open SchwartzIntegral Profile
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

open Corr (forward fromMom SpaceTest)
open Modulation (Test)
open Wightman (derivative momentum_derivative)
open Flux (Ix)
open Null (U)

def diff (i : Ix) := Complex.I • derivative i
def firstDiff (i : Ix) :=
  Complex.I • LineDeriv.lineDerivOpCLM ℂ (SchwartzMap (H4 × Y) ℂ) (coords (U i),(0:Y))

lemma transform_diff (f : SpaceTest) (i : Ix) :
    forward (diff i f) = Source.times i (forward f) := by
  have ht := momentum_derivative i (forward f)
  rw [Corr.right] at ht
  rw [diff,smul_apply,ht,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,
    one_smul,Corr.left]

lemma firstDiff_tensor (f : SpaceTest) (g : S Y) (i : Ix) :
    firstDiff i (tensor f g) = tensor (diff i f) g := by
  apply SchwartzMap.ext
  intro p
  rw [tensor_apply,diff,firstDiff,smul_apply,smul_apply,
    smul_apply,smul_apply,LineDeriv.lineDerivOpCLM_apply,SchwartzMap.lineDerivOp_apply_eq_fderiv,derivative,
    LineDeriv.lineDerivOpCLM_apply,SchwartzMap.lineDerivOp_apply_eq_fderiv]
  let l := ContinuousLinearMap.fst ℝ H4 Y
  let r := ContinuousLinearMap.snd ℝ H4 Y
  have h := ((f.differentiableAt (x := p.1)).hasFDerivAt.comp p l.hasFDerivAt).mul
    ((g.differentiableAt (x := p.2)).hasFDerivAt.comp p r.hasFDerivAt)
  have he : ⇑(tensor f g) = (f ∘ Prod.fst) * (g ∘ Prod.snd) := rfl
  rw [he,h.fderiv]
  simp [l,r]
  ring

def lap : SpaceTest →L[ℂ] SpaceTest := ∑ i : Ix, (diff i).comp (diff i)
def lap₂ : Pairing.Joint Y →L[ℂ] Pairing.Joint Y := ∑ i : Ix, (firstDiff i).comp (firstDiff i)

def square (x : Four) := ∑ i : Ix, (Source.component i x)^2

lemma lap_tensor (f : SpaceTest) (g : S Y) :
    lap₂ (tensor f g) = tensor (lap f) g := by
  apply SchwartzMap.ext
  intro p
  simp only [lap,lap₂,add_apply,ContinuousLinearMap.comp_apply,
    firstDiff_tensor,Fin.sum_univ_four,tensor_apply,add_apply,add_mul]

theorem forward_lap (f : SpaceTest) (x : Four) :
    forward (lap f) x = forward f x * square x := by
  simp only [lap,add_apply,ContinuousLinearMap.comp_apply,
    Fin.sum_univ_four,map_add,transform_diff,add_apply,Source.times_apply,square]
  change _ = forward f x * ((KL.lower x 0 : ℂ)^2 + (KL.lower x 1 : ℂ)^2 +
    (KL.lower x 2 : ℂ)^2 + (KL.lower x 3 : ℂ)^2)
  ring

def iterateL : ℕ → SpaceTest →L[ℂ] SpaceTest
  | 0 => ContinuousLinearMap.id ℂ _
  | n + 1 => lap.comp (iterateL n)
def iterateL₂ : ℕ → Pairing.Joint Y →L[ℂ] Pairing.Joint Y
  | 0 => ContinuousLinearMap.id ℂ _
  | n + 1 => lap₂.comp (iterateL₂ n)

theorem iterate_tensor (m : ℕ) (f : SpaceTest) (g : S Y) :
    iterateL₂ m (tensor f g) = tensor (iterateL m f) g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iterateL₂,iterateL,ContinuousLinearMap.comp_apply,ih,lap_tensor,ContinuousLinearMap.comp_apply]

theorem iterate_transform (m : ℕ) (f : SpaceTest) (x : Four) :
    forward (iterateL m f) x = forward f x * square x ^ m := by
  induction m with
  | zero => simp [iterateL]
  | succ m ih =>
    rw [iterateL,ContinuousLinearMap.comp_apply,forward_lap,ih,mul_assoc,pow_succ]

lemma smooth_square : ContDiff ℝ ∞ square := by
  unfold square
  simp only [Fin.sum_univ_four]
  have hh (i : Ix) := (Source.component i).contDiff (n := ∞) |>.pow 2
  exact (((hh 0).add (hh 1)).add (hh 2)).add (hh 3)

lemma square_scale (x : Four) (c : ℝ) : square (c • x) = (c:ℂ)^2 * square x := by
  simp only [square,_root_.map_smul,Complex.real_smul,mul_pow,Finset.mul_sum]

lemma square_ne {x : Four} (h : x ≠ 0) : square x ≠ 0 := by
  let c : ℝ := x.1^2 + x.2.1^2 + x.2.2.1^2 + x.2.2.2^2
  have he : square x = (c:ℂ) := by
    rw [square,Fin.sum_univ_four]
    change ((KL.lower x 0 : ℂ)^2 + (KL.lower x 1 : ℂ)^2 +
      (KL.lower x 2 : ℂ)^2 + (KL.lower x 3 : ℂ)^2) = _
    simp [c,KL.lower]
  rw [he,Complex.ofReal_ne_zero]
  intro hz
  dsimp only [c] at hz
  apply h
  ext <;> simp <;> nlinarith [sq_nonneg x.1,sq_nonneg x.2.1,sq_nonneg x.2.2.1,sq_nonneg x.2.2.2]

end TensorWightman.QFT.Tests
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Tests
open Schwartz (S)
open SchwartzIntegral Profile
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
open Modulation Growth
open Corr (forward fromMom SpaceTest)
open Profile

def cutoff : ContDiffBump (0:Four) := ⟨1,2,zero_lt_one,by norm_num⟩
def χ : Test := testOfCompact (Complex.ofRealCLM ∘ cutoff)
  (Complex.ofRealCLM.contDiff.comp cutoff.contDiff)
  (cutoff.hasCompactSupport.comp_left (map_zero Complex.ofRealCLM))
def diffCut := inflate χ (by norm_num : (1:ℝ) ≤ 2) - χ

lemma χ_one {p : Four} (h : ‖p‖ ≤ 1) : χ p = 1 := by
  change (cutoff p : ℂ) = _
  rw [cutoff.one_of_mem_closedBall (by rw [Metric.mem_closedBall,dist_zero_right]; exact h)]
  exact Complex.ofReal_one

lemma χ_zero {p : Four} (h : 2 ≤ ‖p‖) : χ p = 0 := by
  change (cutoff p : ℂ) = _
  rw [cutoff.zero_of_le_dist (by rw [dist_zero_right]; exact h)]
  exact Complex.ofReal_zero

lemma dc_apply (x : Four) : diffCut x = χ (shrink 2 x) - χ x := rfl
lemma dc_zero {x : Four} (hx : ‖x‖ ≤ 1) : diffCut x = 0 := by
  rw [dc_apply,χ_one (p := shrink 2 x),χ_one hx,sub_self]
  rw [shrink_norm (by norm_num),← one_div]
  linarith

def taper (m : ℕ) (x : Four) := diffCut x / square x ^ m

lemma smooth_taper (m : ℕ) : ContDiff ℝ ∞ (taper m) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:Four) zero_lt_one] with p hp
    rw [Metric.mem_ball,dist_zero_right] at hp
    simp only [taper,dc_zero hp.le,zero_div]
  unfold taper
  simp only [div_eq_mul_inv]
  exact diffCut.smooth'.contDiffAt.mul ((smooth_square.pow m).contDiffAt.inv
    (pow_ne_zero m (square_ne hx)))

lemma compact_taper (m : ℕ) : HasCompactSupport (taper m) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Four) 4)
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  by_contra! h
  apply hx
  rw [taper,dc_apply,χ_zero (p := shrink 2 x),χ_zero (by linarith : 2 ≤ ‖x‖),sub_self,zero_div]
  rw [shrink_norm (by norm_num),← one_div]
  linarith

def annulus (m : ℕ) := testOfCompact (taper m) (smooth_taper m) (compact_taper m)
lemma annulus_one (m : ℕ) (x : Four) : square x ^ m * annulus m x = diffCut x := by
  by_cases hx : x = 0
  · subst x
    change square (0:Four)^m * (diffCut 0 / _) = _
    simp [dc_zero (show ‖(0:Four)‖ ≤ 1 by simp)]
  exact mul_div_cancel₀ _ (pow_ne_zero m (square_ne hx))

def trunc (f : Test) (n : ℕ) := product f (inflate χ (radius_ge n))
def factor (m n : ℕ) : ℂ := ↑((Growth.radius n ^ (2*m))⁻¹)

lemma expand_shell (f : SpaceTest) (m n : ℕ) :
    factor m n • product (forward (iterateL m f)) (inflate (annulus m) (radius_ge n)) =
      trunc (forward f) (n+1) - trunc (forward f) n := by
  apply SchwartzMap.ext
  intro p
  have he : factor m n * square p ^ m = square (shrink (Growth.radius n) p) ^ m := by
    change _ = square ((Growth.radius n)⁻¹ • p) ^ m
    rw [square_scale,mul_pow,← pow_mul,factor,Complex.ofReal_inv,Complex.ofReal_pow,
      Complex.ofReal_inv,inv_pow]
  have hs : shrink 2 (shrink (Growth.radius n) p) = shrink (Growth.radius (n+1)) p := by
    change (2:ℝ)⁻¹ • ((2:ℝ)^n)⁻¹ • p = ((2:ℝ)^(n+1))⁻¹ • p
    rw [smul_smul,pow_succ,mul_inv_rev]
  rw [smul_apply,smul_eq_mul,product_apply,iterate_transform]
  change factor m n * (forward f p * square p ^ m * annulus m (shrink (Growth.radius n) p)) =
    forward f p * χ (shrink (Growth.radius (n+1)) p) - forward f p * χ (shrink (Growth.radius n) p)
  rw [← mul_assoc,← mul_assoc,mul_comm (factor m n),mul_assoc (forward f p),he,
    mul_assoc,annulus_one,dc_apply,hs,mul_sub]

lemma trunc_fixed (f : Test) (hf : HasCompactSupport ⇑f) :
    ∀ᶠ n in atTop, trunc f n = f := by
  obtain ⟨r,_,hr⟩ := (show IsCompact (tsupport ⇑f) from hf).isBounded.subset_closedBall_lt 0 0
  have ht : Tendsto Growth.radius atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  filter_upwards [ht.eventually (eventually_ge_atTop r)] with n hn
  apply SchwartzMap.ext
  intro p
  change f p * χ (shrink (Growth.radius n) p) = f p
  by_cases hp : f p = 0
  · rw [hp,zero_mul]
  have hu := hr (subset_tsupport _ hp)
  rw [Metric.mem_closedBall,dist_zero_right] at hu
  rw [χ_one,mul_one]
  rw [shrink_norm (radius_ge n),inv_mul_le_iff₀ (radius_pos n),mul_one]
  exact hu.trans hn

lemma factor_bound {k m : ℕ} (h : k+1 ≤ 2*m) (n : ℕ) :
    ‖factor m n‖ * Growth.radius n ^ k ≤ (1/2:ℝ)^n := by
  have hp := radius_pos n
  rw [factor,Complex.norm_real,Real.norm_of_nonneg (by positivity),one_div,inv_pow]
  change _ ≤ (Growth.radius n)⁻¹
  rw [← div_eq_inv_mul,div_le_iff₀ (by positivity),← div_eq_inv_mul,le_div_iff₀ hp,
    ← pow_succ]
  exact pow_le_pow_right₀ (radius_ge n) h

end TensorWightman.QFT.Tests
end
end

section
/-! Convergence of the kernel expansion on arbitrary Schwartz tests. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Tests
open Schwartz (S)
open SchwartzIntegral Profile
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
open Modulation Growth
open Residual (waves waves_re)
open Corr (forward fromMom SpaceTest)
namespace Pairing
variable (B : Pairing Four Y E)

variable [NormedSpace ℝ E]
def step (m n : ℕ) : Joint Y →L[ℂ] E :=
  factor m n • B.panel (annulus m) (radius_ge n)

def depth := B.order + 1

omit [CompleteSpace E] in
theorem majorant :
    ∃ t : Orders, ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Joint Y) (n : ℕ),
      ‖B.step B.depth n F‖ ≤ (1/2:ℝ)^n * (C*cap t F) := by
  obtain ⟨t,C,hC,h⟩ := B.norm_estimate (annulus B.depth)
  refine ⟨t,C,hC,fun F n => ?_⟩
  rw [step,smul_apply,norm_smul]
  refine (mul_le_mul_of_nonneg_left (h (radius_ge n) F) (norm_nonneg _)).trans ?_
  have he := factor_bound (k := B.order) (m := B.depth) (by unfold depth; omega) n
  apply le_trans _ (mul_le_mul_of_nonneg_right he (mul_nonneg hC (apply_nonneg _ _)))
  exact le_of_eq (by ring)

lemma series (F : Joint Y) : Summable (fun n => B.step B.depth n F) := by
  obtain ⟨s,C,_,hh⟩ := B.majorant
  exact Summable.of_norm_bounded
    ((hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right
      (C*cap s F)).summable (hh F)

def lin : Joint Y →ₗ[ℂ] E where
  toFun F := ∑' n, B.step B.depth n F
  map_add' F G := by
    simp only [map_add]
    exact Summable.tsum_add (B.series F) (B.series G)
  map_smul' c F := by
    simp only [_root_.map_smul,RingHom.id_apply]
    exact Summable.tsum_const_smul c (B.series F)

def sumCLM : Joint Y →L[ℂ] E where
  toLinearMap := B.lin
  cont := by
    obtain ⟨s,C,hC,hh⟩ := B.majorant
    apply clm s (2*C) (by positivity)
    intro F
    have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right
      (C*cap s F)
    have h' := Summable.of_nonneg_of_le (fun i => norm_nonneg _) (hh F) h.summable
    refine (norm_tsum_le_tsum_norm h').trans ((Summable.tsum_le_tsum (hh F) h' h.summable).trans ?_)
    rw [h.tsum_eq]
    exact le_of_eq (by ring)

def extend : Joint Y →L[ℂ] E :=
  B.panel χ (radius_ge 0) + B.sumCLM.comp (iterateL₂ B.depth)

theorem partial_sum (f : SpaceTest) (g : S Y) (N : ℕ) :
    B.panel χ (radius_ge 0) (tensor f g) +
      ∑ n ∈ Finset.range N, B.step B.depth n (iterateL₂ B.depth (tensor f g)) =
        B.A (trunc (forward f) N) g := by
  let d (n : ℕ) := B.A (trunc (forward f) n) g
  have hd (n : ℕ) : B.step B.depth n (iterateL₂ B.depth (tensor f g)) = d (n+1) - d n := by
    rw [step,smul_apply,iterate_tensor,panel_tensor]
    change _ = (B.applySecond g) _ - (B.applySecond g) _
    rw [← map_sub,← expand_shell f B.depth n,_root_.map_smul]
    rfl
  simp_rw [hd]
  rw [Finset.sum_range_sub,panel_tensor]
  have h0 : B.A (product (forward f) (inflate χ (radius_ge 0))) g = d 0 := rfl
  rw [h0,add_sub_cancel]

lemma extend_compact (f : SpaceTest) (g : S Y) (hf : HasCompactSupport ⇑(forward f)) :
    B.extend (tensor f g) = B.A (forward f) g := by
  have ht := tendsto_const_nhds (x := B.panel χ (radius_ge 0) (tensor f g)) |>.add
    (B.series (iterateL₂ B.depth (tensor f g))).hasSum.tendsto_sum_nat
  refine tendsto_nhds_unique ht ?_
  apply tendsto_const_nhds.congr'
  filter_upwards [trunc_fixed (forward f) hf] with n hn
  exact ((B.partial_sum f g n).trans (congrArg (fun x => B.A x g) hn)).symm

end Pairing
end TensorWightman.QFT.Tests
end
end
