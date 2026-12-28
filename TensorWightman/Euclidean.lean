module

public import TensorWightman.Boundary
public import TensorWightman.Reflection

@[expose] public section

/-! Agreement, rotations and configurations of distinct points. -/
section
/-! Agreement of tensor charts in arbitrary orders, derived from W0–W3. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Multi
open Profile Tube
open Wightman.System (prepend)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ}

/-- Represent an anchored list of gaps as a genuine prefix followed by
the independently fixed consecutive differences. -/
lemma gaps_as (a : Four) (x : Points (n+1)) :
    gaps a x = prepend a (fun i => x i.succ - x i.castSucc) := by
  funext k
  cases k using Fin.cases <;> simp only [gaps_zero,gaps_succ,prepend,Fin.cons_zero,Fin.cons_succ]

lemma replace_head (hw : W.Fixed) (i : Fin n → L)
    {x : Points n} {a b : Four} (ha : gaps a x ∈ positive n) (hb : gaps b x ∈ positive n) :
    value (W.scalar i) (gaps a x) = value (W.scalar i) (gaps b x) := by
  cases n with
  | zero => rw [Subsingleton.elim (gaps a x) (gaps b x)]
  | succ n =>
    have h : (fun j : Fin n => x j.succ - x j.castSucc) ∈ positive n :=
      fun j => by simpa only [gaps_succ] using! ha j.succ
    rw [gaps_as,gaps_as]
    exact Wightman.System.independent hw i
      (a := a) (b := b) (by simpa only [gaps_zero] using! ha 0)
      (by simpa only [gaps_zero] using! hb 0) h

lemma original_head (hw : W.Fixed) (i : Fin n → L)
    {x : Points n} {b : Four} (ha : delta n x ∈ positive n) (hb : gaps b x ∈ positive n) :
    value (W.scalar i) (delta n x) = value (W.scalar i) (gaps b x) := by
  cases n with
  | zero => rw [Subsingleton.elim (delta _ _) (gaps b x)]
  | succ n =>
    rw [delta_first] at ha ⊢
    exact replace_head hw i ha hb

def Tilt.orient (A : Tilt) (u : Fin n → Fields.Args r) := Fields.turn A.axis (-A.θ) ∘ u

end TensorWightman.QFT.Multi

namespace TensorWightman.QFT.Wightman.Multiplet
open Profile Tube
open Multi
open Fields (Args turn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ} (M : Wightman.Multiplet W r)

def chart (A : Tilt) (u : Fin n → Args r) (x : Points n) : ℂ :=
  M.reading (A.orient u) (A.sheet x)

lemma restore_labels (A : Tilt) (u : Fin n → Args r) : turn A.axis A.θ ∘ A.orient u = u := by
  funext j
  simp only [comp_apply,Tilt.orient,Fields.turn_sum,add_neg_cancel,Fields.turn_zero]

theorem chart_same_order (hw : W.Fixed) (A : Tilt) (u : Fin n → Args r) {x : Points n}
    (hx : Multi.ordered x) (ha : A.chamber x) :
    M.chart A u x = M.reading u (gaps A.dummy x) := by
  have h := M.rotate hw A.axis (A.orient u) (A.ready hx) A.bound (A.turned_ready ha)
  rw [restore_labels,← A.move_eq,Tilt.move,lift_gaps] at h
  have ht := A.turned_ready ha
  rw [← A.move_eq,Tilt.move,lift_gaps] at ht
  exact (replace_head hw (M.label ∘ A.orient u) (A.sheet_pos.mpr ha) ht).trans h

theorem chart_matches (hw : W.Fixed) (A : Tilt) (u : Fin n → Args r) :
    A.Matches (M.amplitude u) (M.amplitude (A.orient u)) := by
  intro x hx ha
  have ho := jump_ordered hx
  exact (original_head hw (M.label ∘ u) hx (A.ready ho)).trans
    (M.chart_same_order hw A u ho ha).symm

theorem chart_free (hw : W.Fixed) (u : Fin n → Args r) {A B : Tilt} (p q : Perm n)
    (hab : Free A.axis B.axis) {x : Points n}
    (ha : A.chamber (x ∘ p)) (hb : B.chamber (x ∘ q)) :
    M.chart A (u ∘ p) (x ∘ p) = M.chart B (u ∘ q) (x ∘ q) :=
  free_overlap hw (M.label ∘ u) p q (M.chart_matches hw A (u ∘ p)) (M.chart_matches hw B (u ∘ q))
    hab ha hb

/-- This includes parallel and opposite axes. Neither spacelike
separation nor agreement of the two permutations is assumed here. -/
theorem charts_agree (hw : W.Fixed) (u : Fin n → Args r) {A B : Tilt} (p q : Perm n)
    {x : Points n} (ha : A.chamber (x ∘ p)) (hb : B.chamber (x ∘ q)) :
    M.chart A (u ∘ p) (x ∘ p) = M.chart B (u ∘ q) (x ∘ q) := by
  obtain ⟨C,s,h₁,h₂,hc⟩ := third A.axis B.axis (chamber_inj ha)
  exact (M.chart_free hw u p s h₁ ha hc).trans (M.chart_free hw u q s h₂ hb hc).symm

theorem atlas_exists {x : Points n} (h : Injective x) :
    ∃ c : Tilt × Perm n, c.1.chamber (x ∘ c.2) := by
  obtain ⟨A,p,_,_,ha⟩ := third alongX alongX h
  exact ⟨(A,p),ha⟩

open scoped Classical in
/-- The common Schwinger section. Zero is merely a totalization at
coincidences, where none of the analytic assertions apply. -/
def schwinger (u : Fin n → Args r) (x : Points n) : ℂ :=
  if h : Injective x then
    let c := (atlas_exists h).choose
    M.chart c.1 (u ∘ c.2) (x ∘ c.2)
  else 0

theorem schwinger_chart (hw : W.Fixed) (u : Fin n → Args r)
    {A : Tilt} (p : Perm n) {x : Points n} (ha : A.chamber (x ∘ p)) :
    M.schwinger u x = M.chart A (u ∘ p) (x ∘ p) := by
  have h := chamber_inj ha
  rw [schwinger,dite_eq_left h]
  exact M.charts_agree hw u _ p (atlas_exists h).choose_spec ha

theorem schwinger_at (hw : W.Fixed) (u : Fin n → Args r)
    {A : Tilt} {x : Points n} (ha : A.chamber x) :
    M.schwinger u x = M.chart A u x :=
  M.schwinger_chart hw u (Equiv.refl _) ha

theorem schwinger_analytic (hw : W.Fixed) (u : Fin n → Args r) :
    AnalyticOnNhd ℝ (M.schwinger u) {x | Injective x} := by
  intro x hx
  obtain ⟨⟨A,p⟩,hp⟩ := atlas_exists hx
  change A.chamber (x ∘ p) at hp
  have h : AnalyticAt ℝ (M.chart A (u ∘ p)) (x ∘ p) :=
    (M.analytic _ _ (A.sheet_pos.mpr hp)).comp (A.sheet_analytic _)
  apply (h.comp (f := permute p) ((permute p).analyticAt x)).congr
  filter_upwards [((A.open_chamber n).preimage (permute p).continuous).eventually_mem
    (x := x) hp] with y hy
  exact (M.schwinger_chart hw u p (A := A) hy).symm

theorem schwinger_perm (hw : W.Fixed) (u : Fin n → Args r)
    (p : Perm n) (x : Points n) :
    M.schwinger (u ∘ p) (x ∘ p) = M.schwinger u x := by
  by_cases hi : Injective x
  · obtain ⟨⟨A,q⟩,hq⟩ := atlas_exists (hi.comp p.injective)
    exact (M.schwinger_chart hw (u ∘ p) q (A := A) hq).trans
      (M.schwinger_chart hw u (q.trans p) (A := A) hq).symm
  have h : ¬Injective (x ∘ p) := fun hc => hi fun i j hij => p.symm.injective
    (hc (show (x ∘ p) (p.symm i) = (x ∘ p) (p.symm j) by simpa))
  rw [schwinger,dite_eq_right h,schwinger,dite_eq_right hi]

lemma schwinger_cont (hw : W.Fixed) (u : Fin n → Args r) {x : Points n}
    (h : Injective x) : ContinuousAt (M.schwinger u) x :=
  (M.schwinger_analytic hw u x h).continuousAt

theorem schwinger_ordered (hw : W.Fixed) (u : Fin n → Args r)
    {a : Four} {x : Points n} (ha : gaps a x ∈ positive n) :
    M.schwinger u x = M.reading u (gaps a x) := by
  have he : Multi.ordered x := by
    cases n with
    | zero => exact fun i => Fin.elim0 i
    | succ n =>
      have h₀ : 0 < a.1 := by simpa only [gaps_zero] using! ha 0
      exact (gaps_positive h₀).mp ha
  obtain ⟨A,_,hc⟩ := time_auxiliary alongX he
  rw [M.schwinger_at hw u hc,M.chart_same_order hw A u he hc]
  exact replace_head hw (M.label ∘ u) (A.ready he) ha

theorem schwinger_time (hw : W.Fixed) (u : Fin n → Args r)
    {x : Points n} (hx : delta n x ∈ positive n) :
    M.schwinger u x = M.reading u (delta n x) := by
  have hp := (gaps_positive (a := unitTime) zero_lt_one).mpr (jump_ordered hx)
  exact (M.schwinger_ordered hw u hp).trans (original_head hw (M.label ∘ u) hx hp).symm

theorem schwinger_space (hw : W.Fixed) (a : Axis) (u : Fin n → Args r)
    {x : Points n} (hx : beyond a (delta n x)) :
    M.schwinger u x = M.spaceReading a u (delta n x) := by
  let A := Tilt.quarter a
  have he : delta n (A.move n x) = a.rotate (delta n x) (π/2) := by
    rw [show a.rotate (delta n x) (π/2) = A.move n (delta n x) from rfl]
    cases n with
    | zero => exact Subsingleton.elim _ _
    | succ n =>
      rw [delta_first,delta_first x,Tilt.move,lift_gaps]
      rfl
  have hp : delta n (A.move n x) ∈ positive n := he.symm ▸ rotate_positive a hx
  have hc : A.chamber x := jump_ordered hp
  rw [M.schwinger_at hw u hc,spaceReading,← he]
  exact (original_head hw (M.label ∘ A.orient u) hp (A.sheet_pos.mpr hc)).symm

theorem schwinger_translate (hw : W.Fixed) (u : Fin n → Args r)
    {x : Points n} (h : Injective x) (v : Four) :
    M.schwinger u (fun i => x i + v) = M.schwinger u x := by
  obtain ⟨⟨A,p⟩,ha⟩ := atlas_exists h
  have hb : A.chamber ((fun i => x i + v) ∘ p) :=
    (A.chamber_shift v (x ∘ p)).mpr ha
  rw [M.schwinger_chart hw u p hb,M.schwinger_chart hw u p (A := A) ha]
  exact congrArg (M.reading (A.orient (u ∘ p))) (A.sheet_shift v (x ∘ p))

end TensorWightman.QFT.Wightman.Multiplet
end
end

section
/-! All Euclidean plane rotations on the common section, including tied projections. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Multi
open Profile Tube
variable {n : ℕ}

def rotate (a : Axis) (θ : ℝ) (n : ℕ) := lift n (Pair.rotate a θ)

lemma rotate_apply (a : Axis) (θ : ℝ) (x : Points n) (i : Fin n) :
    rotate a θ n x i = Pair.rotate a θ (x i) := rfl

lemma rotate_perm (a : Axis) (θ : ℝ) (x : Points n) (p : Perm n) :
    rotate a θ n (x ∘ p) = rotate a θ n x ∘ p := rfl

lemma rotate_zero (a : Axis) (x : Points n) : rotate a 0 n x = x :=
  funext fun i => Pair.rotate_zero a (x i)

lemma rotate_add (a : Axis) (θ φ : ℝ) (x : Points n) :
    rotate a θ n (rotate a φ n x) = rotate a (θ+φ) n x :=
  funext fun i => Pair.rotate_add a θ φ (x i)

lemma rotate_inj (a : Axis) (θ : ℝ) {x : Points n} (h : Injective x) :
    Injective (rotate a θ n x) := by
  intro i j he
  have ht := congrArg (Pair.rotate a (-θ)) he
  rw [rotate_apply,rotate_apply,Pair.rotate_add,Pair.rotate_add,neg_add_cancel,
    Pair.rotate_zero,Pair.rotate_zero] at ht
  exact h ht

namespace Tilt
variable (A : Tilt)

/-- A small displacement within a chart separates all projected ties. -/
def spread (x : Points n) (t : ℝ) : Points n := fun i => x i + (t * i.val) • A.dummy

lemma spread_zero (x : Points n) : A.spread x 0 = x := by
  funext i
  simp [spread]

lemma spread_cont (x : Points n) : Continuous (A.spread x) := by
  unfold spread
  fun_prop

lemma project_spread (x : Points n) (t : ℝ) (i : Fin n) :
    A.project (A.spread x t i) = A.project (x i) + t * i.val := by
  have h : (A.turn A.dummy).1 = 1 := A.dummy_project
  simp only [project,spread,map_add,_root_.map_smul,Prod.fst_add,Prod.smul_fst,h,
    smul_eq_mul,mul_one]

lemma spread_tendsto (x : Points n) : Tendsto (A.spread x) (𝓝[>] 0) (𝓝 x) := by
  simpa only [spread_zero] using! ((A.spread_cont x).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))

lemma spread_inj (x : Points n) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Injective (A.project ∘ A.spread x t) := by
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j →
      A.project (A.spread x t i) ≠ A.project (A.spread x t j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : A.project (x i) = A.project (x j)
    · filter_upwards [self_mem_nhdsWithin] with t ht hij he
      rw [project_spread,project_spread,h,add_right_inj] at he
      have he' := mul_left_cancel₀ (show 0 < t from ht).ne' he
      exact hij (Fin.ext (Nat.cast_injective he'))
    have hc : Continuous (fun t : ℝ =>
        A.project (x i) + t * i.val - (A.project (x j) + t * j.val)) := by fun_prop
    have he := hc.continuousAt.eventually_ne (x := 0) (y := 0) (by simpa [sub_ne_zero])
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds he] with t ht _
    rw [project_spread,project_spread]
    exact sub_ne_zero.mp ht
  filter_upwards [h] with t ht i j hij
  exact by_contra fun he => ht i j he hij

end Tilt
end TensorWightman.QFT.Multi

namespace TensorWightman.QFT.Wightman.Multiplet
open Profile Tube
open Multi
open Fields (Args turn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ} (M : Wightman.Multiplet W r)

theorem turned_ordered (hw : W.Fixed) {A : Tilt} (u : Fin n → Args r) {x : Points n}
    (ha : A.chamber x) :
    M.schwinger u (A.move n x) = M.schwinger (turn A.axis A.θ ∘ u) x := by
  have h : gaps unitTime (A.move n x) ∈ positive n := A.sheet_pos.mpr ha
  rw [M.schwinger_ordered hw u h,M.schwinger_at hw _ ha,chart]
  have he : A.orient (turn A.axis A.θ ∘ u) = u := by
    funext i
    simp only [Tilt.orient,comp_apply,Fields.turn_sum,neg_add_cancel,Fields.turn_zero]
  rw [he]
  rfl

theorem turned_sorted (hw : W.Fixed) (A : Tilt) (u : Fin n → Args r) {x : Points n}
    (h : Injective (A.project ∘ x)) :
    M.schwinger u (A.move n x) = M.schwinger (turn A.axis A.θ ∘ u) x := by
  obtain ⟨p,hp⟩ := sort_values h
  rw [← M.schwinger_perm hw u p,← M.schwinger_perm hw (turn A.axis A.θ ∘ u) p]
  exact M.turned_ordered hw (A := A) (u ∘ p) (x := x ∘ p) hp

theorem schwinger_tilt (hw : W.Fixed) (A : Tilt) (u : Fin n → Args r)
    {x : Points n} (hx : Injective x) :
    M.schwinger u (A.move n x) = M.schwinger (turn A.axis A.θ ∘ u) x := by
  have hi : Injective (A.move n x) := rotate_inj A.axis A.θ hx
  have ht := A.spread_tendsto x
  apply tendsto_nhds_unique_of_eventuallyEq
    ((M.schwinger_cont hw u hi).tendsto.comp (((A.move n).continuous.tendsto x).comp ht))
    ((M.schwinger_cont hw (turn A.axis A.θ ∘ u) hx).tendsto.comp ht)
  filter_upwards [A.spread_inj x] with t h
  exact M.turned_sorted hw A u h

lemma schwinger_small (hw : W.Fixed) (a : Axis) {θ : ℝ} (ht : |θ| < π)
    (u : Fin n → Args r) {x : Points n} (hx : Injective x) :
    M.schwinger u (Multi.rotate a θ n x) = M.schwinger (turn a θ ∘ u) x := by
  rcases lt_trichotomy θ 0 with h|h|h
  · let A : Tilt := ⟨a,-θ,by rwa [abs_neg],Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr h)
      (by rwa [abs_of_neg h] at ht)⟩
    have he := M.schwinger_tilt hw A (turn a θ ∘ u) (rotate_inj a θ hx)
    change M.schwinger (turn a θ ∘ u) (Multi.rotate a (-θ) n (Multi.rotate a θ n x)) =
      M.schwinger (turn a (-θ) ∘ turn a θ ∘ u) _ at he
    rw [Multi.rotate_add,neg_add_cancel,Multi.rotate_zero] at he
    have hu : turn a (-θ) ∘ turn a θ ∘ u = u := by
      funext i
      simp only [comp_apply,Fields.turn_sum,neg_add_cancel,Fields.turn_zero]
    rwa [hu,eq_comm] at he
  · subst θ
    rw [Multi.rotate_zero]
    congr 1
    funext i
    exact (Fields.turn_zero a (u i)).symm
  · exact M.schwinger_tilt hw ⟨a,θ,ht,Real.sin_pos_of_pos_of_lt_pi h
      (by rwa [abs_of_pos h] at ht)⟩ u hx

lemma schwinger_multiple (hw : W.Fixed) (a : Axis) {θ : ℝ} (ht : |θ| < π) (k : ℕ)
    (u : Fin n → Args r) {x : Points n} (hx : Injective x) :
    M.schwinger u (Multi.rotate a (k*θ) n x) = M.schwinger (turn a (k*θ) ∘ u) x := by
  induction k generalizing u with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,Multi.rotate_zero]
    congr 1
    funext i
    exact (Fields.turn_zero a (u i)).symm
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_comm ((k:ℝ)*θ) θ,← Multi.rotate_add,
      M.schwinger_small hw a ht u (rotate_inj _ _ hx),ih]
    congr 1
    funext i
    simp only [comp_apply,Fields.turn_sum,add_comm]

/-- Covariance under all time-space turns, also at distinct events
with equal projected coordinates in either frame. -/
theorem schwinger_rotate (hw : W.Fixed) (a : Axis) (θ : ℝ) (u : Fin n → Args r)
    {x : Points n} (hx : Injective x) :
    M.schwinger u (a.rotate x θ) = M.schwinger (turn a θ ∘ u) x := by
  obtain ⟨k,hk⟩ := exists_nat_gt (|θ| / π)
  have hp : 0 < (k:ℝ) := (div_nonneg (abs_nonneg θ) Real.pi_pos.le).trans_lt hk
  have ht : |θ/k| < π := by
    rw [abs_div,abs_of_pos hp,div_lt_iff₀ hp,mul_comm]
    exact (div_lt_iff₀ Real.pi_pos).mp hk
  change M.schwinger u (Multi.rotate a θ n x) = _
  simpa only [mul_div_cancel₀ θ hp.ne'] using! M.schwinger_multiple hw a ht k u hx

end TensorWightman.QFT.Wightman.Multiplet
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Wightman
open Profile Tube
open Fields (Args Index act realBoost wick turn basis)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ}

open Lists (Cut)
open TensorWightman.QFT.Wightman.System (prepend)
open Corr (rt quarter toTime)
open Matrix

def reflectArg (u : Args r) := Fields.T (Fields.adj u)

lemma reflect_twice (u : Args r) : reflectArg (reflectArg u) = u := by
  simp [reflectArg,Fields.T,Fields.adj,Fields.act,Pol.adj_T,Pol.adj_adj,Pol.reflection_time]

end TensorWightman.QFT.Wightman
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Multi
open Profile Tube
variable {n m l : ℕ}
open Lists (Cut)
open Corr (rt)
open Wightman.System (prepend)

lemma rt_sub (x y : Four) : rt (x-y) = rt x - rt y := by
  apply Prod.ext <;> simp [rt,neg_sub]
  ring

def shift (a : Four) (x : Points n) : Points n := fun i => x i - a

lemma delta_shift (x : Points n) (a : Four) :
    delta n (shift a x) = Cut.absorb (rt a) (delta n x) := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [delta_first,delta_first x,Cut.absorb]
    funext i
    cases i using Fin.cases with
    | zero =>
      rw [gaps_zero]
      change x 0 - a = gaps (x 0) x 0 - rt (rt a)
      rw [gaps_zero,show rt (rt a) = a by simp [rt]]
    | succ j =>
      change gaps _ _ j.succ = gaps _ _ j.succ
      rw [gaps_succ,gaps_succ,shift,shift,sub_sub_sub_cancel_right]

lemma zero_prepend (x : Points n) :
    delta (n+1) (prepend 0 x) = prepend 0 (delta n x) := by
  have h := tail_jump (prepend 0 x) 0
  simp only [sub_zero,prepend,Fin.cons_zero,Fin.cons_succ] at h
  apply (Fin.cons_self_tail (delta (n+1) (prepend 0 x))).symm.trans
  rw [show delta (n+1) (prepend 0 x) 0 = 0 from jump_zero (prepend 0 x),prepend,h]
  rfl

lemma shift_head (x : Points (n+1)) (y : Points m) :
    delta (m+1) (shift (rt (x 0)) (Fin.cons (rt (x 0)) y)) =
    prepend 0 (Cut.absorb (delta (n+1) x 0) (delta m y)) := by
  have h : shift (rt (x 0)) (Fin.cons (rt (x 0)) y) = prepend 0 (shift (rt (x 0)) y) := by
    funext j
    cases j using Fin.cases <;> simp [shift,prepend]
  rw [h,zero_prepend,delta_shift,show rt (rt (x 0)) = x 0 by simp [rt],
    show delta (n+1) x 0 = x 0 from jump_zero x]

lemma shift_tail (x : Points (n+1)) :
    delta n (shift (x 0) (Fin.tail x)) = Fin.tail (delta (n+1) x) := by
  simpa only [sub_zero] using! (tail_jump x 0).symm

lemma anchor_formula (x : Points n) :
    gaps unitTime x = Cut.anchor (delta n x) := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ n =>
    rw [Cut.anchor,delta_first,gaps_as,gaps_as]
    simp only [prepend,Fin.tail_cons]; rfl

lemma shifted_join (D : Cut n m l) (x : Points n) (y : Points m) (a : Four) :
    gaps unitTime (D.join (rt ∘ shift a x) (shift (rt a) y)) =
      gaps unitTime (D.join (rt ∘ x) y) := by
  have h := gaps_shift unitTime (-rt a) (D.join (rt ∘ x) y)
  have he : (fun i => D.join (rt ∘ x) y i + -rt a) =
      D.join (rt ∘ shift a x) (shift (rt a) y) := by
    change (fun q => q + -rt a) ∘ D.join (rt ∘ x) y = _
    rw [D.join_map]
    have hr : (fun q => q + -rt a) ∘ (rt ∘ x) = rt ∘ shift a x := by
      funext i
      simp only [comp_apply,shift,rt_sub]
      rfl
    rw [hr]
    congr 1
  rwa [he] at h

theorem seam (D : Cut n m l) (x : Points n) (y : Points m) :
    gaps unitTime (D.join (rt ∘ x) y) = D.fuse (delta n x) (delta m y) := by
  induction D with
  | start m => exact anchor_formula y
  | step C ih =>
    rw [Cut.join,Cut.fuse]
    change gaps _ (C.join (rt ∘ Fin.tail x) (Fin.cons (rt (x 0)) y)) = _
    rw [← shifted_join C _ _ (x 0),ih,shift_tail,shift_head]

end TensorWightman.QFT.Multi

namespace TensorWightman.QFT.Wightman.Multiplet
open Profile Tube
open Multi
open Fields (Args turn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ} (M : Wightman.Multiplet W r)
open Lists (Cut)
variable {m l : ℕ}

theorem gram_time (D : Cut n m l) (hw : W.Fixed) (u : Fin n → Args r) (v : Fin m → Args r)
    {x : Points n} {y : Points m}
    (hx : delta n x ∈ positive n) (hy : delta m y ∈ positive m) :
    M.schwinger (reflected D u v) (D.join (Corr.rt ∘ x) y) =
    ⟪M.state u (delta n x),M.state v (delta m y)⟫_ℂ := by
  have h := D.fuse_positive hx hy
  rw [← seam] at h
  rw [M.schwinger_ordered hw _ h,seam]
  exact M.time D hw u v hx hy

end TensorWightman.QFT.Wightman.Multiplet

end
end

section
/-! Finite labeled configurations. Multisets keep track of the labels during regrouping. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Multi
open Profile Tube
open Fields (Args)
open Lists (Cut)
variable {n m l : ℕ} {X Y : Type} {Tag : Type} {r : Tag → ℕ}

abbrev Config (r : Tag → ℕ) := Multiset (Args r × Four)

def tab (g : Fin n → X) := (List.ofFn g : Multiset X)
def pack (u : Fin n → Args r) (x : Points n) : Config r :=
  tab (fun i => (u i,x i))

def Simple (F : Config r) : Prop := (F.map Prod.snd).Nodup

def Upper (F : Config r) : Prop := Simple F ∧ ∀ e ∈ F, 0 < e.2.1

lemma mem_tab {x : X} {g : Fin n → X} : x ∈ tab g ↔ ∃ i, g i = x := List.mem_ofFn (f := g) (a := x)

lemma card_tab (g : Fin n → X) : Multiset.card (tab g) = n := List.length_ofFn (f := g)

lemma map_tab (f : X → Y) (g : Fin n → X) : (tab g).map f = tab (f ∘ g) := by
  simp only [tab, Multiset.map_coe, List.map_ofFn]

lemma simple_pack {u : Fin n → Args r} {x : Points n} :
    Simple (pack u x) ↔ Injective x := by
  rw [Simple,pack,map_tab]
  exact List.nodup_ofFn

lemma represent (F : Config r) :
    ∃ (n : ℕ) (u : Fin n → Args r) (x : Points n), F = pack u x := by
  refine ⟨F.toList.length, Prod.fst ∘ F.toList.get, Prod.snd ∘ F.toList.get,?_⟩
  change F = (List.ofFn F.toList.get : Multiset _)
  rw [List.ofFn_get,Multiset.coe_toList]

lemma pack_zero (u : Fin 0 → Args r) (x : Points 0) : pack u x = 0 := by simp [pack,tab]

lemma pack_one (u : Args r) (x : Four) :
    pack (fun _ : Fin 1 => u) (Pair.single x) = {(u,x)} := by simp [pack,tab,List.ofFn_succ,Pair.single]

lemma mem_pack {e : Args r × Four} {u : Fin n → Args r} {x : Points n} :
    e ∈ pack u x ↔ ∃ i, (u i,x i) = e := mem_tab

lemma upper_pack {u : Fin n → Args r} {x : Points n} :
    Upper (pack u x) ↔ Injective x ∧ x ∈ positive n := by
  rw [Upper,simple_pack]
  constructor
  · exact fun h => ⟨h.1, fun i => h.2 _ (mem_pack.mpr ⟨i,rfl⟩)⟩
  · rintro ⟨hi,hp⟩
    refine ⟨hi,fun e he => ?_⟩
    obtain ⟨i,rfl⟩ := mem_pack.mp he
    exact hp i

lemma tab_succ (x : Fin (n+1) → X) : tab x = {x 0} + tab (Fin.tail x) := by
  rw [tab,List.ofFn_succ,Multiset.singleton_add,tab,Multiset.cons_coe]
  rfl

lemma tab_join (D : Cut n m l) (x : Fin n → X) (y : Fin m → X) :
    tab (D.join x y) = tab x + tab y := by
  induction D with
  | start m => rw [show tab x = 0 by simp [tab],zero_add]; rfl
  | step C ih =>
    rw [Cut.join,ih,tab_succ (Fin.cons (x 0) y),Fin.cons_zero,
      Fin.tail_cons,tab_succ x]
    ac_rfl

lemma pack_join (D : Cut n m l) (u : Fin n → Args r) (v : Fin m → Args r)
    (x : Points n) (y : Points m) :
    pack (D.join u v) (D.join x y) = pack u x + pack v y := by
  let f (i : Fin n) := (u i,x i)
  let g (i : Fin m) := (v i,y i)
  have he : (fun i => (D.join u v i,D.join x y i)) = D.join f g := by
    funext i
    apply Prod.ext
    · exact (congrFun (D.join_map Prod.fst f g) i).symm
    · exact (congrFun (D.join_map Prod.snd f g) i).symm
  rw [pack,he,tab_join]
  rfl

lemma pack_perm (u : Fin n → Args r) (x : Points n) (p : Perm n) :
    pack (u ∘ p) (x ∘ p) = pack u x :=
  Multiset.coe_eq_coe.mpr (p.ofFn_comp_perm (fun i => (u i,x i)))

lemma pack_perm_of_eq {u v : Fin n → Args r} {x y : Points n}
    (hi : Injective x) (h : pack u x = pack v y) :
    ∃ p : Perm n, u = v ∘ p ∧ x = y ∘ p := by
  have hh (i : Fin n) : ∃ j, (v j,y j) = (u i,x i) :=
    mem_pack.mp (h ▸ (show (u i,x i) ∈ pack u x from mem_pack.mpr ⟨i,rfl⟩))
  choose p hp using hh
  have he (i : Fin n) : y (p i) = x i := congrArg Prod.snd (hp i)
  have hin : Injective p := fun i j hij =>
    hi ((he i).symm.trans ((congrArg y hij).trans (he j)))
  exact ⟨Equiv.ofBijective p ⟨hin,Finite.injective_iff_surjective.mp hin⟩,
    funext fun i => (congrArg Prod.fst (hp i)).symm,funext fun i => (he i).symm⟩

def change (f : Args r → Args r) (g : Four → Four) (F : Config r) : Config r :=
  F.map (Prod.map f g)

lemma change_pack (f : Args r → Args r) (g : Four → Four) (u : Fin n → Args r) (x : Points n) :
    change f g (pack u x) = pack (f ∘ u) (g ∘ x) := by
  rw [change,pack,map_tab]
  rfl

lemma change_comp (f h : Args r → Args r) (g k : Four → Four) (F : Config r) :
    change f g (change h k F) = change (f ∘ h) (g ∘ k) F := by
  rw [change,change,Multiset.map_map]
  rfl

lemma change_add (f : Args r → Args r) (g : Four → Four) (F G : Config r) :
    change f g (F+G) = change f g F + change f g G := Multiset.map_add _ _ _

lemma change_zero (f : Args r → Args r) (g : Four → Four) :
    change f g 0 = 0 := Multiset.map_zero _

lemma change_one (f : Args r → Args r) (g : Four → Four) (u : Args r) (x : Four) :
    change f g {(u,x)} = {(f u,g x)} := Multiset.map_singleton _ _

lemma Simple.change {F : Config r} (h : Simple F) (f : Args r → Args r)
    {g : Four → Four} (hg : Injective g) : Simple (change f g F) := by
  unfold Multi.change Simple
  rw [Multiset.map_map]
  have ht := Multiset.Nodup.map hg h
  rw [Multiset.map_map] at ht
  exact ht

lemma Simple.add {F G : Config r} (h : Simple F) (k : Simple G)
    (d : ∀ u ∈ F, ∀ v ∈ G, u.2 ≠ v.2) : Simple (F+G) := by
  rw [Simple,Multiset.map_add,Multiset.nodup_add]
  refine ⟨h,k,Multiset.disjoint_left.mpr ?_⟩
  intro x hx hy
  obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨v,hv,he⟩ := Multiset.mem_map.mp hy
  exact d u hu v hv he.symm

def theta (F : Config r) := change (Fields.T ∘ Fields.adj) Corr.rt F
def rho (a : Axis) (F : Config r) := change (Fields.X a ∘ Fields.adj) (Corr.rx a) F
def orient (a : Axis) (F : Config r) := change (Corr.toTime a) (Corr.quarter a) F
def translate (v : Four) (F : Config r) := change id (fun x => x+v) F

lemma theta_pack (u : Fin n → Args r) (x : Points n) :
    theta (pack u x) = pack (Fields.T ∘ Fields.adj ∘ u) (Corr.rt ∘ x) := change_pack _ _ _ _

lemma theta_add (F G : Config r) : theta (F+G) = theta F + theta G := change_add _ _ _ _

lemma rt_inj : Injective Corr.rt := by
  have h : Involutive Corr.rt := fun x => by simp [Corr.rt]
  exact h.injective

lemma Upper.separate {F G : Config r} (h : Upper F) (g : Upper G) :
    Simple (theta F + G) := by
  apply Simple.add (h.1.change _ rt_inj) g.1
  intro u hu v hv he
  obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hu
  have hneg : (Corr.rt w.2).1 < 0 := neg_neg_of_pos (h.2 w hw)
  have ht : Corr.rt w.2 = v.2 := he
  rw [ht] at hneg
  exact lt_asymm hneg (g.2 v hv)

end TensorWightman.QFT.Multi

namespace TensorWightman.QFT.Wightman.Multiplet
open Profile Tube
open Multi
open Fields (Args turn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ} (M : Wightman.Multiplet W r)

theorem independent_indexing (hw : W.Fixed) {u : Fin n → Args r} {x : Points n}
    {m : ℕ} {v : Fin m → Args r} {y : Points m} (he : pack u x = pack v y) :
    M.schwinger u x = M.schwinger v y := by
  have hn : n = m := by
    have h := congrArg Multiset.card he
    rwa [pack,pack,card_tab,card_tab] at h
  subst m
  by_cases hi : Injective x
  · obtain ⟨p,rfl,rfl⟩ := pack_perm_of_eq hi he
    exact M.schwinger_perm hw _ _ _
  have hj : ¬Injective y := by
    rw [← simple_pack (u := v),← he,simple_pack]
    exact hi
  rw [schwinger,dite_eq_right hi,schwinger,dite_eq_right hj]

/-- Evaluate a finite configuration in any enumeration. -/
def evaluate (F : Config r) : ℂ := M.schwinger
  (Prod.fst ∘ F.toList.get) (Prod.snd ∘ F.toList.get)

lemma evaluate_pack (hw : W.Fixed) (u : Fin n → Args r) (x : Points n) :
    M.evaluate (pack u x) = M.schwinger u x := by
  apply M.independent_indexing hw
  change (List.ofFn (pack u x).toList.get : Multiset _) = pack u x
  rw [List.ofFn_get,Multiset.coe_toList]

lemma evaluate_add (hw : W.Fixed) {m : ℕ} (u : Fin n → Args r) (v : Fin m → Args r)
    (x : Points n) (y : Points m) :
    M.evaluate (pack u x + pack v y) =
    M.schwinger ((Lists.Cut.atLength n m).join u v) ((Lists.Cut.atLength n m).join x y) := by
  rw [← pack_join (Lists.Cut.atLength n m),M.evaluate_pack hw]

lemma evaluate_translate (hw : W.Fixed) {F : Config r} (h : Simple F) (v : Four) :
    M.evaluate (Multi.translate v F) = M.evaluate F := by
  obtain ⟨n,u,x,rfl⟩ := represent F
  rw [Multi.translate,change_pack,M.evaluate_pack hw,M.evaluate_pack hw]
  exact M.schwinger_translate hw u (simple_pack.mp h) v

lemma gram_config (hw : W.Fixed) {m : ℕ} (u : Fin n → Args r) (v : Fin m → Args r)
    {x : Points n} {y : Points m} (hx : delta n x ∈ positive n) (hy : delta m y ∈ positive m) :
    M.evaluate (theta (pack u x) + pack v y) =
    ⟪M.state u (delta n x),M.state v (delta m y)⟫_ℂ := by
  rw [theta_pack,M.evaluate_add hw]
  exact M.gram_time _ hw u v hx hy

end TensorWightman.QFT.Wightman.Multiplet
end
end
