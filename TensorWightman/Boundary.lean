module

public import TensorWightman.Continuation
public import TensorWightman.Polarization

@[expose] public section

/-! Ordered chambers and agreement through local commutativity. -/
section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Multi
open Profile Tube
variable {n : ℕ}
namespace Tilt
variable (A : Tilt)

/-- The two distributions belong to the original and turned polarizations. -/
def Matches (F G : Dist n) : Prop := ∀ x : Points n, delta n x ∈ positive n →
  A.chamber x → value F (delta n x) = value G (A.sheet x)

def edge (G : Dist n) (s : ℝ) (x : Points n) :=
  ray G (A.sheet (base s x)) (A.tangent n (times n x)) (-Complex.I)

def Regular (x : Points n) : Prop :=
  A.chamber (places n x) ∧ strict (A.sheet (places n x)) (A.tangent n (times n x)) (-Complex.I)

lemma simultaneous {x : Points n} (hx : Instant x) (ha : A.chamber x) : A.Regular x := by
  rw [Regular,(instant_parts hx).1,(instant_parts hx).2,map_zero]
  exact ⟨ha,strict_vanishing _ (A.sheet_pos.mpr ha)⟩

lemma regular_open (n : ℕ) : IsOpen {x : Points n | A.Regular x} :=
  ((A.open_chamber n).preimage (places n).continuous).inter
    ((Residual.interior_open (Cone.cone n)).preimage
      (path_cont (-Complex.I) ((A.sheet_cont n).comp (places n).continuous)
        ((A.tangent n).continuous.comp (times n).continuous)))

lemma base_cont (n : ℕ) : Continuous (fun p : ℝ × Points n => base p.1 p.2) :=
  ((places n).continuous.comp continuous_snd).add (continuous_fst.smul continuous_const)

lemma base_zero (x : Points n) : base 0 x = places n x := by simp [base]

lemma edge_cont (G : Dist n) {x : Points n} (hx : A.Regular x) :
    ContinuousAt (uncurry (A.edge G)) (0,x) := by
  apply ray_cont G ((A.sheet_cont n).comp (base_cont n))
    ((A.tangent n).continuous.comp ((times n).continuous.comp continuous_snd))
  simpa only [comp_apply,base_zero] using! hx.2

/-- For positive real damping we can first rotate the real ordered
points and then continue the times to their physical boundary. -/
lemma edge_identify {F G : Dist n} (he : A.Matches F G)
    {x : Points n} {s : ℝ} (hs : 0 < s) (hc : A.chamber (base s x))
    (hz : strict (A.sheet (base s x)) (A.tangent n (times n x)) (-Complex.I)) :
    damped F s x = A.edge G s x := by
  apply transfer_real (base_positive hs x) (A.sheet_pos.mpr hc) (strict_base hs x) hz
  let g (t : ℝ) := base s x + t • times n x
  have hg : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
  have hg₀ : g 0 = base s x := by simp [g]
  have h₁ : ∀ᶠ t in 𝓝 0, delta n (g t) ∈ positive n :=
    ((positive_open n).preimage ((delta n).continuous.comp hg)).mem_nhds
      (show delta n (g 0) ∈ positive n by rw [hg₀]; exact base_positive hs x)
  have h₂ : ∀ᶠ t in 𝓝 0, A.chamber (g t) :=
    ((A.open_chamber n).preimage hg).mem_nhds
      (show A.chamber (g 0) by rwa [hg₀])
  filter_upwards [h₁,h₂] with t h₁ h₂
  simpa only [g,map_add,_root_.map_smul,sheet_add] using! he _ h₁ h₂

lemma edge_germ {F G : Dist n} (he : A.Matches F G)
    {x : Points n} (hx : A.Regular x) :
    ∀ᶠ w : ℝ × Points n in 𝓝 (0,x), 0 < w.1 → damped F w.1 w.2 = A.edge G w.1 w.2 := by
  have hc : ∀ᶠ w : ℝ × Points n in 𝓝 (0,x), A.chamber (base w.1 w.2) :=
    ((A.open_chamber n).preimage (base_cont n)).mem_nhds
      (show A.chamber (base 0 x) by rw [base_zero]; exact hx.1)
  have hz := strict_near (a := ((0:ℝ),x))
    ((A.sheet_cont n).comp (base_cont n))
    ((A.tangent n).continuous.comp ((times n).continuous.comp continuous_snd))
    (z := -Complex.I) (by simpa only [comp_apply,base_zero] using! hx.2)
  filter_upwards [hc,hz] with w hw hw' hs
  exact A.edge_identify he hs hw hw'

/-- Weak boundary values against products shrinking in *all* time and
space variables recover the tilted analytic evaluation pointwise. -/
theorem sharp_limit {F G : Dist n} (he : A.Matches F G)
    {x : Points n} (hx : A.Regular x) {c : ℕ → ℂ}
    (hw : ∀ k, Tendsto (fun s =>
      ∫ v, productTest (toEvents n x) k v * damped F s (toPoints n v))
      (𝓝[>] (0:ℝ)) (𝓝 (c k))) : Tendsto c atTop (𝓝 (A.edge G 0 x)) := by
  let f : ℝ × Events n → ℝ × Points n := fun w => (w.1,toPoints n w.2)
  have hf : Continuous f := continuous_fst.prodMk ((toPoints n).continuous.comp continuous_snd)
  have hf₀ : f (0,toEvents n x) = (0,x) := by simp only [f,to_from]
  have hc : ContinuousAt (uncurry (A.edge G)) (f (0,toEvents n x)) := by
    rw [hf₀]
    exact A.edge_cont G hx
  have hg : ∀ᶠ w : ℝ × Points n in 𝓝 (f (0,toEvents n x)),
      0 < w.1 → damped F w.1 w.2 = A.edge G w.1 w.2 := by
    rw [hf₀]
    exact A.edge_germ he hx
  have ht := local_limit (F := fun s v => damped F s (toPoints n v))
    (G := fun s v => A.edge G s (toPoints n v))
    (fun s hs => (damped_cont F hs).comp (toPoints n).continuous)
    (hc.comp hf.continuousAt) ((hf.tendsto _).eventually hg) hw
  simpa only [to_from] using! ht

end Tilt

def scaled (x : Points n) (t : ℝ) := places n x + t • times n x

lemma scaled_zero (x : Points n) : scaled x 0 = places n x := by simp [scaled]

lemma scaled_place (x : Points n) (t : ℝ) : places n (scaled x t) = places n x := by
  funext i
  simp [scaled,places_apply,times_apply]

lemma scaled_time (x : Points n) (t : ℝ) : times n (scaled x t) = t • times n x := by
  funext i
  simp [scaled,places_apply,times_apply]

namespace Tilt
variable (A : Tilt)

lemma edge_scaled (G : Dist n) (x : Points n) (t : ℝ) :
    A.edge G 0 (scaled x t) =
      ray G (A.sheet (places n x)) (A.tangent n (times n x)) (↑t * -Complex.I) := by
  rw [edge,base_zero,scaled_place,scaled_time,_root_.map_smul,ray,ray,path,path,
    Residual.line,Residual.line,_root_.map_smul]
  congr 2
  ext1 p
  simp only [add_apply,smul_apply,Complex.real_smul,
    smul_eq_mul]
  ring

lemma sheet_split (x : Points n) :
    A.sheet (places n x) + A.tangent n (times n x) = A.sheet x := by
  simpa only [one_smul,split_points] using! (A.sheet_add (places n x) (times n x) 1).symm

lemma edge_to_real {B : Tilt} {G H : Dist n} {x y : Points n}
    (hp : A.chamber (places n x)) (hq : B.chamber (places n y))
    (hx : A.chamber x) (hy : B.chamber y)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), A.edge G 0 (scaled x t) = B.edge H 0 (scaled y t)) :
    value G (A.sheet x) = value H (B.sheet y) := by
  have hz : A.sheet (places n x) + A.tangent n (times n x) ∈ positive n := by
    rw [sheet_split]; exact A.sheet_pos.mpr hx
  have hw : B.sheet (places n y) + B.tangent n (times n y) ∈ positive n := by
    rw [sheet_split]; exact B.sheet_pos.mpr hy
  simp only [edge_scaled] at he
  simpa only [sheet_split] using!
    transfer_imag (A.sheet_pos.mpr hp) (B.sheet_pos.mpr hq) hz hw he

/-- A genuinely open set of real Minkowski boundary values supplies
a full-dimensional Euclidean germ. -/
theorem real_germ {B : Tilt} {G H : Dist n} {x : Points n} (p q : Perm n)
    (hi : Instant x) (hp : A.chamber (x ∘ p)) (hq : B.chamber (x ∘ q))
    (he : ∀ᶠ y in 𝓝 x, A.edge G 0 (y ∘ p) = B.edge H 0 (y ∘ q)) :
    ∀ᶠ y in 𝓝 x, value G (A.sheet (y ∘ p)) = value H (B.sheet (y ∘ q)) := by
  have hc : Tendsto (places n) (𝓝 x) (𝓝 x) := by
    simpa only [(instant_parts hi).1] using! (places n).continuous.tendsto x
  have h₁ : ∀ᶠ y in 𝓝 x, A.chamber (y ∘ p) :=
    ((A.open_chamber n).preimage (permute p).continuous).mem_nhds hp
  have h₂ : ∀ᶠ y in 𝓝 x, B.chamber (y ∘ q) :=
    ((B.open_chamber n).preimage (permute q).continuous).mem_nhds hq
  filter_upwards [h₁,h₂,hc.eventually h₁,hc.eventually h₂,hc.eventually he.eventually_nhds]
    with y h₁' h₂' ha hb hy
  apply A.edge_to_real (x := y ∘ p) (y := y ∘ q) ha hb h₁' h₂'
  have h : Tendsto (scaled y) (𝓝 0) (𝓝 (places n y)) := by
    rw [← scaled_zero]
    exact (show Continuous (scaled y) from continuous_const.add
      (continuous_id.smul continuous_const)).tendsto _
  exact h.eventually hy

/-- Propagate a Euclidean germ along a segment joining any two tuples
in the same intersection of ordering chambers. -/
theorem propagate {B : Tilt} {G H : Dist n} {x y : Points n} (p q : Perm n)
    (hp : A.chamber (x ∘ p)) (hq : B.chamber (x ∘ q))
    (hp' : A.chamber (y ∘ p)) (hq' : B.chamber (y ∘ q))
    (he : ∀ᶠ u in 𝓝 x, value G (A.sheet (u ∘ p)) = value H (B.sheet (u ∘ q))) :
    value G (A.sheet (y ∘ p)) = value H (B.sheet (y ∘ q)) := by
  let g (t : ℝ) := x + t • (y - x)
  have h : Tendsto g (𝓝 0) (𝓝 x) := by
    have hc : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
    simpa only [show g 0 = x by simp [g]] using! hc.tendsto 0
  let u := A.sheet (x ∘ p)
  let v := B.sheet (x ∘ q)
  let a := A.sheet (y ∘ p) - u
  let b := B.sheet (y ∘ q) - v
  have ha : u + a = A.sheet (y ∘ p) := add_sub_cancel _ _
  have hb : v + b = B.sheet (y ∘ q) := add_sub_cancel _ _
  have h₁ : strict u a 1 := strict_one (ha.symm ▸ A.sheet_pos.mpr hp')
  have h₂ : strict v b 1 := strict_one (hb.symm ▸ B.sheet_pos.mpr hq')
  have hr : ∀ᶠ t : ℝ in 𝓝 0, ray G u a (↑t * 1) = ray H v b (↑t * 1) := by
    filter_upwards [h.eventually he] with t ht
    rw [mul_one,ray_real,ray_real]
    change value G (A.sheet ((x ∘ p) + t • ((y ∘ p) - (x ∘ p)))) =
      value H (B.sheet ((x ∘ q) + t • ((y ∘ q) - (x ∘ q)))) at ht
    rw [sheet_line,sheet_line] at ht
    exact ht
  have hh := compare_rays (A.sheet_pos.mpr hp) (B.sheet_pos.mpr hq) h₁ h₂ one_ne_zero hr
  rwa [ray_one,ray_one,ha,hb] at hh

end Tilt
end TensorWightman.QFT.Multi
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Multi
open Profile Tube
open Pairing
open Corr (SpaceTest forward)
open Wightman.System (lower smear)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ}

def minkMap (v : Four) : Four →ₗ[ℝ] ℝ where
  toFun := mink v
  map_add' p q := by simp only [mink,Prod.fst_add,Prod.snd_add,dot_add']; ring
  map_smul' a p := by
    simp only [mink,Prod.smul_fst,Prod.smul_snd,dot_scale',smul_eq_mul,RingHom.id_apply]
    ring

lemma mink_sum (v : Four) (p : Points n) :
    mink v (∑ i, p i) = ∑ i, mink v (p i) := map_sum (minkMap v) _ _

lemma mink_diff (v u w : Four) : mink (v - u) w = mink v w - mink u w := by
  simp [mink,dot]
  ring

lemma tail_jump (x : Points (n+1)) (v : Four) :
    Fin.tail (delta (n+1) (fun j => x j - v)) =
    delta n (fun i => x i.succ - x 0) := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ n =>
    funext i
    change jump (fun j => x j - v) i.succ = jump (fun k => x k.succ - x 0) i
    rw [jump_succ,sub_sub_sub_cancel_right]
    cases i using Fin.cases <;> simp [jump_zero,jump_succ,sub_sub_sub_cancel_right]

/-- Discrete summation by parts includes the gap from the initial plane.
The induction carries the reference event v to the next step. -/
lemma summation (x p : Points n) (v : Four) :
    (∑ i, mink (delta n (fun j => x j - v) i) (Lists.sums p i)) =
      ∑ i, mink (x i - v) (p i) := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    have ha : delta (n+1) (fun j => x j - v) 0 = x 0 - v := jump_zero (fun j => x j - v)
    have hb (i : Fin n) : delta (n+1) (fun j => x j - v) i.succ =
        delta n (fun k => x k.succ - x 0) i := congrFun (tail_jump x v) i
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ (fun i => mink (x i - v) (p i)),ha,
      Lists.sums_zero,mink_sum,Fin.sum_univ_succ,add_assoc,add_right_inj]
    simp only [hb,Lists.sums_succ]
    rw [ih (fun k => x k.succ) (Fin.tail p) (x 0),← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change mink (x 0 - v) (p i.succ) + mink (x i.succ - x 0) (p i.succ) = _
    simp only [mink_diff]
    ring

theorem sum_by_parts (x p : Points n) :
    (∑ i, mink (delta n x i) (Lists.sums p i)) = ∑ i, mink (x i) (p i) := by
  simpa only [sub_zero] using! summation x p 0

/-- One Schwartz test in each field position. The test on the right
is the very one used to construct the word distribution. -/
theorem transformed (φ : SchwartzMap (Events n) ℂ) (f : Fin n → SpaceTest)
    (he : ∀ v, φ v = ∏ i, f i (v i)) (p : Points n) :
    (∫ v, φ v * Complex.exp (wave n v p)) =
      Wightman.System.flip n (Lists.elementary (forward ∘ f)) p := by
  let q := (Lists.gaps n).symm (lower n p)
  have hq : Lists.sums q = lower n p := (Lists.gaps n).apply_symm_apply _
  have ht := factor_transform φ f he (Lists.sums q) q (fun x => sum_by_parts x q)
  rw [hq] at ht
  change (∫ v, φ v * Complex.exp (wave n v (lower n (lower n p)))) = _ at ht
  have hd : lower n (lower n p) = p := (lower n).symm_apply_apply _
  rw [hd] at ht
  change _ = Lists.simple (forward ∘ f) q
  rw [Lists.simple_eval]
  exact ht

lemma physical_smear (f : SpaceTest) : smear (forward f) = Wightman.adapt f := by
  rw [smear,ContinuousLinearMap.comp_apply,Corr.right]

theorem weak_word (hw : W.Fixed) (i : Fin n → L)
    (φ : SchwartzMap (Events n) ℂ) (f : Fin n → SpaceTest)
    (he : ∀ v, φ v = ∏ j, f j (v j)) :
    Tendsto (fun s => ∫ v, φ v * damped (W.scalar i) s (toPoints n v))
      (𝓝[>] (0:ℝ)) (𝓝 ⟪d.o.Ω,(W.letters i (Wightman.adapt ∘ f) : E)⟫_ℂ) := by
  have ht := weak (W.scalar i) (Wightman.System.spectral hw i d.o.Ω)
    φ _ (transformed φ f he)
  have h : W.scalar i (Wightman.System.flip n (Lists.elementary (forward ∘ f))) =
      ⟪d.o.Ω,(W.letters i (Wightman.adapt ∘ f) : E)⟫_ℂ := by
    change ⟪d.o.Ω,W.distribution i _⟫_ℂ = _
    rw [W.on_products,show smear ∘ forward ∘ f = Wightman.adapt ∘ f from
      funext fun j => physical_smear (f j)]
  rwa [h] at ht

theorem weak_original (hw : W.Fixed) (i : Fin n → L) (x : Points n) (k : ℕ) :
    Tendsto (fun s => ∫ v, productTest (toEvents n x) k v *
      damped (W.scalar i) s (toPoints n v)) (𝓝[>] (0:ℝ)) (𝓝 (originalValue W i x k)) :=
  weak_word hw i _ (fun j => localTest (coords (x j)) k)
    (fun v => product_local (toEvents n x) v k)

theorem point_original (hw : W.Fixed) (i : Fin n → L)
    {A : Tilt} {G : Dist n} (hm : A.Matches (W.scalar i) G)
    {x : Points n} (hx : A.Regular x) :
    Tendsto (originalValue W i x) atTop (𝓝 (A.edge G 0 x)) :=
  A.sharp_limit hm hx (weak_original hw i x)

theorem point_reorder (hw : W.Fixed) (i : Fin n → L)
    {A : Tilt} {G : Dist n} (p : Perm n) (hm : A.Matches (W.scalar (i ∘ p)) G)
    {x : Points n} (hs : spacelike x) (hx : A.Regular (x ∘ p)) :
    Tendsto (originalValue W i x) atTop (𝓝 (A.edge G 0 (x ∘ p))) :=
  (point_original hw _ hm hx).congr' (perm_original W i hs p)

/-- A boundary identity in the full space of independent real times
and positions, for two unrelated permutations of an arbitrary word. -/
theorem common_edge (hw : W.Fixed) (i : Fin n → L) {A B : Tilt} {G H : Dist n}
    (p q : Perm n) (hg : A.Matches (W.scalar (i ∘ p)) G)
    (hh : B.Matches (W.scalar (i ∘ q)) H) {x : Points n}
    (hi : Instant x) (hp : A.chamber (x ∘ p)) (hq : B.chamber (x ∘ q)) :
    ∀ᶠ y in 𝓝 x, A.edge G 0 (y ∘ p) = B.edge H 0 (y ∘ q) := by
  have ha : ∀ᶠ y in 𝓝 x, A.Regular (y ∘ p) :=
    ((A.regular_open n).preimage (permute p).continuous).mem_nhds
      (A.simultaneous (hi.permute p) hp)
  have hb : ∀ᶠ y in 𝓝 x, B.Regular (y ∘ q) :=
    ((B.regular_open n).preimage (permute q).continuous).mem_nhds
      (B.simultaneous (hi.permute q) hq)
  filter_upwards [(open_spacelike n).eventually_mem (hi.spacelike (chamber_inj hp)),ha,hb]
    with y hs ha' hb'
  exact tendsto_nhds_unique (point_reorder hw i p hg hs ha') (point_reorder hw i q hh hs hb')

theorem free_overlap (hw : W.Fixed) (i : Fin n → L) {A B : Tilt} {G H : Dist n}
    (p q : Perm n) (hg : A.Matches (W.scalar (i ∘ p)) G)
    (hh : B.Matches (W.scalar (i ∘ q)) H) (hab : Free A.axis B.axis)
    {y : Points n} (hp' : A.chamber (y ∘ p)) (hq' : B.chamber (y ∘ q)) :
    value G (A.sheet (y ∘ p)) = value H (B.sheet (y ∘ q)) := by
  obtain ⟨x,hx,hp,hq⟩ := witness hab p q
  have he := common_edge hw i p q hg hh hx hp hq
  exact A.propagate p q hp hq hp' hq' (A.real_germ p q hx hp hq he)

end TensorWightman.QFT.Multi
end
end

section
/-! Arbitrarily small tilts separate a finite configuration and avoid two prescribed axes. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Multi
open Profile Tube
open Pairing
variable {n : ℕ}

def vector (t : ℝ) : Space3 := (1,t,t^2)
def length (t : ℝ) := Real.sqrt (dot (vector t) (vector t))

lemma length_pos (t : ℝ) : 0 < length t := by
  apply Real.sqrt_pos.mpr
  simp only [vector,dot]
  nlinarith [sq_nonneg t,sq_nonneg (t^2)]

def axis (t : ℝ) : Axis where
  e := (length t)⁻¹ • vector t
  unit := by
    have h := (length_pos t).ne'
    have hs : dot (vector t) (vector t) = length t ^ 2 :=
      (Real.sq_sqrt (Spectrum.sq_nonneg _)).symm
    rw [dot_scal,dot_scale',hs]
    field_simp

lemma avoid_vector {v : Space3} (hv : v ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), dot (vector t) v ≠ 0 := by
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  by_cases hx : v.1 = 0
  · by_cases hy : v.2.1 = 0
    · have hz : v.2.2 ≠ 0 := fun h => hv (Prod.ext hx (Prod.ext hy h))
      filter_upwards [ht] with t h
      simp only [dot,vector,hx,hy,mul_zero,zero_add]
      exact mul_ne_zero (pow_ne_zero 2 h.ne') hz
    have hc : Continuous (fun t : ℝ => v.2.1 + t * v.2.2) := by fun_prop
    have he := hc.continuousAt.eventually_ne (x := 0) (y := 0) (by simpa)
    filter_upwards [ht,eventually_nhdsWithin_of_eventually_nhds he] with t h he'
    rw [show dot (vector t) v = t * (v.2.1 + t * v.2.2) by simp [dot,vector,hx]; ring]
    exact mul_ne_zero h.ne' he'
  have hc : Continuous (fun t => dot (vector t) v) := by unfold dot vector; fun_prop
  exact eventually_nhdsWithin_of_eventually_nhds
    (hc.continuousAt.eventually_ne (x := 0) (y := 0) (by simpa [dot,vector]))

lemma avoid_axis {v : Space3} (hv : v ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), dot (axis t).e v ≠ 0 := by
  filter_upwards [avoid_vector hv] with t ht
  change dot ((length t)⁻¹ • vector t) v ≠ _
  rw [dot_scal]
  exact mul_ne_zero (inv_ne_zero (length_pos t).ne') ht

lemma transverse (a : Axis) : ∃ v : Space3, v ≠ 0 ∧ dot a.e v = 0 := by
  by_cases h : a.e.1 = 0
  · exact ⟨(1,0,0),by simp,by simp [dot,h]⟩
  refine ⟨(-a.e.2.1,a.e.1,0),fun e => h (congrArg (fun x : Space3 => x.2.1) e),?_⟩
  unfold dot
  dsimp
  ring

lemma free_eventually (a : Axis) : ∀ᶠ t in 𝓝[>] (0:ℝ), Free a (axis t) := by
  obtain ⟨v,hv,h⟩ := transverse a
  filter_upwards [avoid_axis hv] with t ht
  exact ⟨v,h,ht⟩

lemma sort_values {f : Fin n → ℝ} (hf : Injective f) :
    ∃ p : Perm n, StrictMono (f ∘ p) := by
  let s := Finset.univ.image f
  have hcard : s.card = n := by
    rw [Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_fin]
  let e := s.orderEmbOfFin hcard
  have hit (i : Fin n) : ∃ j, f j = e i := by
    obtain ⟨j,_,h⟩ := Finset.mem_image.mp (s.orderEmbOfFin_mem hcard i)
    exact ⟨j,h⟩
  choose p hp using hit
  have hi : Injective p := by
    intro i j hij
    apply e.injective
    rw [← hp,← hp,hij]
  exact ⟨Equiv.ofBijective p ⟨hi,Finite.injective_iff_surjective.mp hi⟩,
    fun i j hij => (hp i).trans_lt ((e.strictMono hij).trans_eq (hp j).symm)⟩

def projection (a : Axis) (θ : ℝ) (q : Four) : ℝ :=
  Real.cos θ * q.1 + Real.sin θ * dot a.e q.2

lemma projection_zero (a : Axis) (q : Four) : projection a 0 q = q.1 := by
  simp [projection]

lemma lim_proj (a : Axis) (q : Four) : Tendsto (fun θ => projection a θ q)
    (𝓝[>] (0:ℝ)) (𝓝 q.1) := by
  have h : Continuous (fun θ => projection a θ q) := by unfold projection; fun_prop
  simpa only [projection_zero] using! (h.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))

lemma tilted : ∀ᶠ t : ℝ in 𝓝[>] 0, |t| < π ∧ 0 < Real.sin t := by
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds Real.pi_pos)] with t ht hπ
  exact ⟨by rwa [abs_of_pos ht],Real.sin_pos_of_pos_of_lt_pi ht hπ⟩

lemma avoid_ties (x : Points n) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i j, (x i).2 ≠ (x j).2 →
      dot (axis t).e (x i).2 ≠ dot (axis t).e (x j).2 := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : (x i).2 = (x j).2
  · exact Eventually.of_forall fun _ h' => (h' h).elim
  filter_upwards [avoid_axis (sub_ne_zero.mpr h)] with t ht _
  rw [sub_eq_add_neg,dot_add',dot_neg'',← sub_eq_add_neg,sub_ne_zero] at ht
  exact ht

lemma preserve (a : Axis) (x : Points n) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i j, (x i).1 < (x j).1 →
      projection a t (x i) < projection a t (x j) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : (x i).1 < (x j).1
  · filter_upwards [(lim_proj a (x i)).eventually_lt (lim_proj a (x j)) h] with t ht _
    exact ht
  exact Eventually.of_forall fun _ hj => (h hj).elim

/-- Every strict time comparison is preserved. Tied times are separated
by the spatial component of the new axis. -/
theorem auxiliary (a b : Axis) {x : Points n} (hx : Injective x) :
    ∃ A : Tilt, Free a A.axis ∧ Free b A.axis ∧ Injective (A.project ∘ x) ∧
      ∀ i j, (x i).1 < (x j).1 → A.project (x i) < A.project (x j) := by
  obtain ⟨u,hu,hv,hw⟩ := ((free_eventually a).and
    ((free_eventually b).and (avoid_ties x))).exists
  obtain ⟨t,⟨ht,hs⟩,hp⟩ := (tilted.and (preserve (axis u) x)).exists
  let A : Tilt := ⟨axis u,t,ht,hs⟩
  have he (q : Four) : A.project q = projection (axis u) t q := A.project_eq q
  refine ⟨A,hu,hv,?_,fun i j hij => by rw [he,he]; exact hp i j hij⟩
  intro i j hij
  rw [comp_apply,comp_apply,he,he] at hij
  rcases lt_trichotomy (x i).1 (x j).1 with h|h|h
  · exact ((hp i j h).ne hij).elim
  · apply hx
    refine Prod.ext h (by_contra fun hn => hw i j hn ?_)
    rw [projection,projection,h,add_right_inj] at hij
    exact mul_left_cancel₀ hs.ne' hij
  · exact ((hp j i h).ne hij.symm).elim

theorem third (a b : Axis) {x : Points n} (hx : Injective x) :
    ∃ (A : Tilt) (p : Perm n), Free a A.axis ∧ Free b A.axis ∧ A.chamber (x ∘ p) := by
  obtain ⟨A,h₁,h₂,h,_⟩ := auxiliary a b hx
  obtain ⟨p,hp⟩ := sort_values h
  exact ⟨A,p,h₁,h₂,hp⟩

lemma time_auxiliary (a : Axis) {x : Points n} (hx : ordered x) :
    ∃ A : Tilt, Free a A.axis ∧ A.chamber x := by
  have hi : Injective x := hx.injective.of_comp (g := x) (f := Prod.fst)
  obtain ⟨A,h,_,_,hm⟩ := auxiliary a a hi
  exact ⟨A,h,fun i j hij => hm i j (hx hij)⟩

end TensorWightman.QFT.Multi
end
end
