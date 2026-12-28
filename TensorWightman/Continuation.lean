module

public import TensorWightman.Poincare

@[expose] public section

open scoped ContDiff

/-! Several-point localization and continuation in rotation parameters. -/
section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Multi
open Profile Tube
open Metric
variable {n : ℕ}

abbrev Events (n : ℕ) := Fin n → H4

def bump (x : H4) (k : ℕ) : ContDiffBump x :=
  ⟨(1 / ((k:ℝ) + 1))/2, 1 / ((k:ℝ) + 1), by positivity, half_lt_self (by positivity)⟩

def weight (a : Events n) (k : ℕ) (x : Events n) : ℝ :=
  ∏ i, (bump (a i) k).normed volume (x i)

lemma weight_nonneg (a : Events n) (k : ℕ) (x : Events n) : 0 ≤ weight a k x :=
  Finset.prod_nonneg fun i _ => (bump (a i) k).nonneg_normed _

lemma weight_unit (a : Events n) (k : ℕ) : (∫ x, weight a k x) = 1 := by
  unfold weight
  refine (integral_fintype_prod_eq_prod (μ := fun _ => volume) (ι := Fin n) (E := fun _ => H4)
    (fun i => (bump (a i) k).normed volume)).trans ?_
  simp [ContDiffBump.integral_normed]

lemma weight_smooth (a : Events n) (k : ℕ) : ContDiff ℝ ∞ (weight a k) :=
  contDiff_prod (f := fun i (x : Events n) => (bump (a i) k).normed volume (x i))
    fun i _ => (bump (a i) k).contDiff_normed.comp (contDiff_apply ℝ (fun _ => H4) i)

lemma weight_small {a x : Events n} {k : ℕ} (h : weight a k x ≠ 0) :
    dist x a ≤ 1 / ((k:ℝ) + 1) := by
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  have hm : x i ∈ tsupport ((bump (a i) k).normed volume) :=
    subset_tsupport _ (fun hz => h (Finset.prod_eq_zero (Finset.mem_univ i) hz))
  rw [ContDiffBump.tsupport_normed_eq] at hm
  exact mem_closedBall.mp hm

lemma weight_compact (a : Events n) (k : ℕ) : HasCompactSupport (weight a k) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall a (1 / ((k:ℝ) + 1)))
    fun _ hx => mem_closedBall.mpr (weight_small hx)

def productTest (a : Events n) (k : ℕ) : SchwartzMap (Events n) ℂ :=
  testOfCompact (Complex.ofReal ∘ weight a k)
    (Complex.ofRealCLM.contDiff.comp (weight_smooth a k))
    ((weight_compact a k).comp_left Complex.ofReal_zero)

lemma product_apply (a : Events n) (k : ℕ) (x : Events n) :
    productTest a k x = ∏ i, (↑((bump (a i) k).normed volume (x i)) : ℂ) := by
  change (↑(weight a k x) : ℂ) = _
  rw [weight,Complex.ofReal_prod]

lemma average_close (a : Events n) (k : ℕ) {g : Events n → ℂ} (hg : Continuous g)
    {b : ℂ} {ε : ℝ} (he : ∀ x, weight a k x ≠ 0 → dist (g x) b < ε) :
    dist (∫ x, productTest a k x * g x) b ≤ ε := by
  have hc := weight_compact a k
  have hi : Integrable (weight a k) :=
    (weight_smooth a k).continuous.integrable_of_hasCompactSupport hc
  have hI : Integrable (fun x => productTest a k x * g x) :=
    ((productTest a k).continuous.mul hg).integrable_of_hasCompactSupport
      ((hc.comp_left (show Complex.ofReal 0 = 0 from Complex.ofReal_zero)).mul_right (f' := g))
  have hb : (∫ x, weight a k x • b) = b := by rw [integral_smul_const,weight_unit,one_smul]
  have hε : (∫ x, weight a k x * ε) = ε := by rw [integral_mul_const,weight_unit,one_mul]
  rw [dist_eq_norm]
  conv_lhs => arg 1; rhs; rw [← hb]
  rw [← integral_sub hI (hi.smul_const b),← hε]
  apply norm_integral_le_of_norm_le (hi.mul_const ε)
  filter_upwards with x
  change ‖(↑(weight a k x) : ℂ) * g x - weight a k x • b‖ ≤ _
  by_cases hx : weight a k x = 0
  · simp [hx]
  rw [← smul_eq_mul,Complex.coe_smul,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (weight_nonneg a k x),← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (he x hx).le (weight_nonneg a k x)

/-- First take the weak boundary at fixed bump size. A local continuous
extension identifies the subsequent sharp-point limit. The two limits
are never exchanged. -/
theorem local_limit {a : Events n} {F G : ℝ → Events n → ℂ} {c : ℕ → ℂ}
    (hf : ∀ s : ℝ, 0 < s → Continuous (F s))
    (hg : ContinuousAt (uncurry G) (0,a))
    (he : ∀ᶠ w : ℝ × Events n in 𝓝 (0,a), 0 < w.1 → F w.1 w.2 = G w.1 w.2)
    (hweak : ∀ k, Tendsto (fun s => ∫ x, productTest a k x * F s x)
      (𝓝[>] (0:ℝ)) (𝓝 (c k))) :
    Tendsto c atTop (𝓝 (G 0 a)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨I,hI,V,hV,h⟩ := mem_nhds_prod_iff.mp
    (inter_mem he (hg.preimage_mem_nhds (ball_mem_nhds _ (half_pos hε))))
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hV
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hr)] with k hk
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  apply le_of_tendsto ((hweak k).dist tendsto_const_nhds)
  have hi : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ I := eventually_nhdsWithin_of_eventually_nhds hI
  filter_upwards [hi,self_mem_nhdsWithin] with s hs hs'
  apply average_close a k (hf s hs')
  intro x hx
  have hv := hr' (mem_ball.mpr ((weight_small hx).trans_lt hk))
  have h' := h (show (s,x) ∈ I ×ˢ V from ⟨hs,hv⟩)
  rw [show F s x = G s x from h'.1 hs']
  exact mem_ball.mp h'.2

end TensorWightman.QFT.Multi
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Multi
open Profile Tube
variable {n : ℕ}
open Pairing

def jump : {n : ℕ} → Points n → Points n
  | 0, _ => 0
  | _+1, x => Fin.cons (x 0) (fun i => x i.succ - x i.castSucc)

lemma jump_zero (x : Points (n+1)) : jump x 0 = x 0 := by rw [jump,Fin.cons_zero]

lemma jump_succ (x : Points (n+1)) (i : Fin n) :
    jump x i.succ = x i.succ - x i.castSucc := by rw [jump,Fin.cons_succ]

def delta (n : ℕ) : Points n →L[ℝ] Points n :=
  LinearMap.toContinuousLinearMap {
    toFun := jump
    map_add' := by
      intro x y
      cases n with
      | zero => exact Subsingleton.elim _ _
      | succ n =>
        funext i
        cases i using Fin.cases with
        | zero => simp only [jump_zero,Pi.add_apply]
        | succ i => simp only [jump_succ,Pi.add_apply]; abel
    map_smul' := by
      intro t x
      cases n with
      | zero => exact Subsingleton.elim _ _
      | succ n =>
        funext i
        cases i using Fin.cases <;>
          simp only [jump_zero,jump_succ,Pi.smul_apply,smul_sub,RingHom.id_apply] }

def lead (n : ℕ) (a : Four) : Points n := fun i => if i.val = 0 then a else 0

def rel (n : ℕ) : Points n →L[ℝ] Points n :=
  ContinuousLinearMap.pi fun i =>
    if i.val = 0 then 0 else (ContinuousLinearMap.proj i).comp (delta n)

lemma rel_zero (x : Points (n+1)) : rel (n+1) x 0 = 0 := by simp [rel]

lemma rel_succ (x : Points (n+1)) (i : Fin n) :
    rel (n+1) x i.succ = x i.succ - x i.castSucc := by
  simp only [rel,ContinuousLinearMap.pi_apply,Fin.val_succ,Nat.succ_ne_zero,
    ite_false,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply]
  exact jump_succ x i

def gaps (a : Four) (x : Points n) : Points n := lead n a + rel n x

lemma gaps_zero (a : Four) (x : Points (n+1)) : gaps a x 0 = a := by
  simp [gaps,lead,rel_zero]

lemma gaps_succ (a : Four) (x : Points (n+1)) (i : Fin n) :
    gaps a x i.succ = x i.succ - x i.castSucc := by
  simp [gaps,lead,rel_succ]

def unitTime : Four := (1,0)
def clock (n : ℕ) : Points n := fun _ => unitTime

/-- In the order of the word, add one unit of real time per gap. -/
def ranks (n : ℕ) : Points n := fun i => ((i.val:ℝ)+1,0)

lemma rank_diffs (n : ℕ) : delta n (ranks n) = clock n := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ n =>
    change jump _ = _
    funext i
    cases i using Fin.cases with
    | zero => simp [jump_zero,ranks,clock,unitTime]
    | succ i => simp [jump_succ,ranks,clock,unitTime]

def ordered (x : Points n) : Prop := StrictMono (fun i => (x i).1)

theorem gaps_positive {a : Four} (ha : 0 < a.1) {x : Points n} :
    gaps a x ∈ positive n ↔ ordered x := by
  cases n with
  | zero => exact ⟨fun _ i => Fin.elim0 i, fun _ i => Fin.elim0 i⟩
  | succ n =>
    rw [ordered, Fin.strictMono_iff_lt_succ]
    constructor
    · intro h i
      simpa only [gaps_succ,Prod.fst_sub,sub_pos] using! h i.succ
    · intro h i
      cases i using Fin.cases with
      | zero => rwa [gaps_zero]
      | succ i => simpa only [gaps_succ,Prod.fst_sub,sub_pos] using! h i

lemma delta_first (x : Points (n+1)) : delta (n+1) x = gaps (x 0) x := by
  change jump _ = _
  funext i
  cases i using Fin.cases <;> simp only [jump_zero,gaps_zero,jump_succ,gaps_succ]

lemma jump_ordered {x : Points n} (h : delta n x ∈ positive n) : ordered x := by
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n =>
    rw [delta_first] at h
    exact (gaps_positive (a := x 0) (by simpa only [gaps_zero] using! h 0)).mp h

lemma gaps_cont (a : Four) (n : ℕ) : Continuous (gaps (n := n) a) :=
  continuous_const.add (rel n).continuous

lemma order_open (n : ℕ) : IsOpen {x : Points n | ordered x} := by
  have h : {x : Points n | ordered x} = gaps unitTime ⁻¹' positive n :=
    Set.ext fun _ => (gaps_positive (a := unitTime) zero_lt_one).symm
  rw [h]
  exact (positive_open n).preimage (gaps_cont _ _)

def lift (n : ℕ) (f : Four →L[ℝ] Four) : Points n →L[ℝ] Points n :=
  ContinuousLinearMap.pi fun i => f.comp (ContinuousLinearMap.proj i)

lemma lift_apply (f : Four →L[ℝ] Four) (x : Points n) (i : Fin n) :
    lift n f x i = f (x i) := rfl

lemma lift_gaps (f : Four →L[ℝ] Four) (a : Four) (x : Points n) :
    lift n f (gaps a x) = gaps (f a) (lift n f x) := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ n =>
    funext i
    cases i using Fin.cases <;> simp only [lift_apply,gaps_zero,gaps_succ,map_sub]

def times (n : ℕ) : Points n →L[ℝ] Points n :=
  lift n ((ContinuousLinearMap.fst ℝ ℝ Space3).prod 0)

def places (n : ℕ) : Points n →L[ℝ] Points n :=
  lift n ((0 : Four →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ Space3))

lemma times_apply (x : Points n) (i : Fin n) : times n x i = ((x i).1,0) := rfl
lemma places_apply (x : Points n) (i : Fin n) : places n x i = (0,(x i).2) := rfl

lemma split_points (x : Points n) : places n x + times n x = x := by
  funext i
  simp only [Pi.add_apply,places_apply,times_apply,Prod.mk_add_mk,zero_add,add_zero]

lemma delta_place (x : Points n) (i : Fin n) : (delta n (places n x) i).1 = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [delta_first]
    cases i using Fin.cases <;> simp [gaps_zero,gaps_succ,places_apply]

lemma delta_time (x : Points n) (i : Fin n) : (delta n (times n x) i).2 = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [delta_first]
    cases i using Fin.cases <;> simp [gaps_zero,gaps_succ,times_apply]

lemma displaced {s : ℝ} (hs : 0 < s) (x : Points n) :
    delta n (places n x + s • ranks n) ∈ positive n := by
  intro i
  simp only [map_add,_root_.map_smul,rank_diffs,Pi.add_apply,Pi.smul_apply,Prod.fst_add,
    Prod.smul_fst,delta_place,clock,unitTime,smul_eq_mul,mul_one,zero_add]
  exact hs

lemma gaps_add (a : Four) (x y : Points n) (t : ℝ) :
    gaps a (x + t • y) = gaps a x + t • rel n y := by
  rw [gaps,gaps,map_add,_root_.map_smul,add_assoc]

lemma gaps_shift (a v : Four) (x : Points n) :
    gaps a (fun i => x i + v) = gaps a x := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ n =>
    funext i
    cases i using Fin.cases <;> simp only [gaps_zero,gaps_succ,add_sub_add_right_eq_sub]

end TensorWightman.QFT.Multi
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Multi
open Profile Tube
open Residual (Form packet)
variable {n : ℕ}

def path (x v : Points n) : ℂ → Form (Points n) :=
  Residual.line (Cone.exponent n x) (Cone.exponent n v)

def ray (W : Dist n) (x v : Points n) (z : ℂ) :=
  W (packet (Cone.cone n) (path x v z))

def strict (x v : Points n) (z : ℂ) := path x v z ∈ Residual.interior (Cone.cone n)

lemma path_real (x v : Points n) (t : ℝ) :
    path x v t = Cone.exponent n (x + t • v) := by
  rw [path,Residual.line,map_add,_root_.map_smul]
  ext1 p
  simp [Complex.real_smul]

lemma ray_real (W : Dist n) (x v : Points n) (t : ℝ) :
    ray W x v t = value W (x + t • v) := by rw [ray,path_real]; rfl

lemma ray_one (W : Dist n) (x v : Points n) :
    ray W x v 1 = value W (x + v) := by
  simpa using! ray_real W x v 1

lemma path_zero (x v : Points n) : path x v 0 = Cone.exponent n x := by
  simpa using! path_real x v 0

lemma strict_zero {x : Points n} (v : Points n) (hx : x ∈ positive n) :
    strict x v 0 := by rw [strict,path_zero]; exact Cone.damping hx

lemma strict_one {x v : Points n} (hx : x+v ∈ positive n) :
    strict x v 1 := by
  rw [strict,← Complex.ofReal_one,path_real,one_smul]
  exact Cone.damping hx

lemma path_cont {X : Type} [TopologicalSpace X] {x v : X → Points n} (z : ℂ)
    (hx : Continuous x) (hv : Continuous v) :
    Continuous (fun p => path (x p) (v p) z) :=
  ((Cone.exponent n).continuous.comp hx).add
    ((continuous_const (y := z)).smul ((Cone.exponent n).continuous.comp hv))

lemma strict_near {X : Type} [TopologicalSpace X] {a : X} {x v : X → Points n} {z : ℂ}
    (hx : Continuous x) (hv : Continuous v) (h : strict (x a) (v a) z) :
    ∀ᶠ p in 𝓝 a, strict (x p) (v p) z :=
  ((Residual.interior_open _).preimage (path_cont z hx hv)).mem_nhds h

lemma ray_cont (W : Dist n) {X : Type} [TopologicalSpace X] {a : X}
    {x v : X → Points n} {z : ℂ} (hx : Continuous x) (hv : Continuous v)
    (h : strict (x a) (v a) z) :
    ContinuousAt (fun p => ray W (x p) (v p) z) a :=
  W.continuous.continuousAt.comp (f := fun p => packet (Cone.cone n) (path (x p) (v p) z))
    ((Residual.packet_cont h).comp (f := fun p => path (x p) (v p) z) (path_cont z hx hv).continuousAt)

lemma strict_convex (x v : Points n) : Convex ℝ {z | strict x v z} := by
  intro z hz w hw a b ha hb he
  have hl : path x v (a • z + b • w) = a • path x v z + b • path x v w := by
    ext1 p
    simp only [path,Residual.line,add_apply,smul_apply,
      add_smul,smul_add,smul_assoc]
    rw [add_add_add_comm,← add_smul,he,one_smul]
  change path x v (a • z + b • w) ∈ Residual.interior (Cone.cone n)
  rw [hl]
  exact Residual.interior_convex (Cone.cone n) hz hw ha hb he

lemma direction_accumulation {f g : ℂ → ℂ} {c : ℂ} (hc : c ≠ 0)
    (he : ∀ᶠ t : ℝ in 𝓝 0, f (↑t*c) = g (↑t*c)) :
    (0:ℂ) ∈ closure ({z | f z = g z} \ {0}) := by
  have ht : Tendsto (fun t : ℝ => ↑t*c) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Pi.mul_apply,Complex.ofReal_zero,zero_mul] using!
      ((Complex.continuous_ofReal.mul continuous_const).tendsto 0 :
        Tendsto (fun t : ℝ => ↑t*c) _ _).mono_left
          (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  apply mem_closure_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds he] with t ht he
  exact ⟨he,mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt ht)) hc⟩

/-- The two lines may use unrelated tensor coefficients and gap orders.
Their common damping set is convex, so the endpoints suffice. -/
theorem compare_rays {F G : Dist n} {x v y w : Points n} {z c : ℂ}
    (hx : x ∈ positive n) (hy : y ∈ positive n)
    (hz : strict x v z) (hw : strict y w z) (hc : c ≠ 0)
    (he : ∀ᶠ t : ℝ in 𝓝 0, ray F x v (↑t*c) = ray G y w (↑t*c)) :
    ray F x v z = ray G y w z := by
  let U := {q | strict x v q} ∩ {q | strict y w q}
  have hf : AnalyticOnNhd ℂ (ray F x v) U :=
    fun _ h => Residual.line_analytic F _ h.1
  have hg : AnalyticOnNhd ℂ (ray G y w) U :=
    fun _ h => Residual.line_analytic G _ h.2
  exact hf.eqOn_of_preconnected_of_mem_closure hg
    ((strict_convex x v).inter (strict_convex y w)).isPreconnected
    ⟨strict_zero v hx,strict_zero w hy⟩ (direction_accumulation hc he) ⟨hz,hw⟩

lemma strict_vanishing {x : Points n} (z : ℂ) (hx : x ∈ positive n) :
    strict x 0 z := by
  have h : path x 0 z = Cone.exponent n x := by
    ext1 p
    simp [path,Residual.line]
  rw [strict,h]
  exact Cone.damping hx

theorem transfer_real {F G : Dist n} {x v y w : Points n}
    (hx : x ∈ positive n) (hy : y ∈ positive n)
    (hz : strict x v (-Complex.I)) (hw : strict y w (-Complex.I))
    (he : ∀ᶠ t : ℝ in 𝓝 0, value F (x + t • v) = value G (y + t • w)) :
    ray F x v (-Complex.I) = ray G y w (-Complex.I) := by
  apply compare_rays hx hy hz hw one_ne_zero
  simpa only [mul_one,ray_real] using! he

theorem transfer_imag {F G : Dist n} {x v y w : Points n}
    (hx : x ∈ positive n) (hy : y ∈ positive n)
    (hz : x + v ∈ positive n) (hw : y + w ∈ positive n)
    (he : ∀ᶠ t : ℝ in 𝓝 0,
      ray F x v (↑t * -Complex.I) = ray G y w (↑t * -Complex.I)) :
    value F (x + v) = value G (y + w) := by
  rw [← ray_one,← ray_one]
  exact compare_rays hx hy (strict_one hz) (strict_one hw)
    (neg_ne_zero.mpr Complex.I_ne_zero) he

end TensorWightman.QFT.Multi
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Multi
open Profile Tube
open Residual (Form packet)
open Pairing (dot)
variable {n : ℕ}

def toPoints (n : ℕ) : Events n →L[ℝ] Points n :=
  ContinuousLinearMap.pi fun i => coords.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.proj i)

def toEvents (n : ℕ) : Points n →L[ℝ] Events n :=
  ContinuousLinearMap.pi fun i => coords.toContinuousLinearMap.comp
    (ContinuousLinearMap.proj i)

lemma to_from (x : Points n) : toPoints n (toEvents n x) = x :=
  funext fun i => coords.symm_apply_apply (x i)

def realWave (n : ℕ) : Points n →L[ℝ] Form (Points n) :=
  (Cone.exponent n).comp ((delta n).comp (places n)) +
    (-Complex.I) • ((Cone.exponent n).comp ((delta n).comp (times n)))

def wave (n : ℕ) : Events n →L[ℝ] Form (Points n) := (realWave n).comp (toPoints n)

lemma phase_formula (x p : Points n) :
    realWave n x p =
      ↑(Cone.temporal (delta n x) p + Cone.positional (delta n x) p) * Complex.I := by
  have ht : Cone.temporal (delta n (places n x)) p = 0 := by
    simp [Cone.temporal,delta_place]
  have hs : Cone.positional (delta n (times n x)) p = 0 := by
    simp [Cone.positional,delta_time,dot]
  have hj : delta n x = delta n (places n x) + delta n (times n x) :=
    (congrArg (delta n) (split_points x)).symm.trans (map_add _ _ _)
  rw [hj,Cone.t_add,Cone.s_add,ht,hs]
  change Cone.exponent n (delta n (places n x)) p +
    -Complex.I * Cone.exponent n (delta n (times n x)) p = _
  apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
    Complex.I_im,Cone.exponent_re,Cone.exponent_im,hs,ht] <;> ring

lemma pure (v : Events n) (p : Points n) : (wave n v p).re = 0 := by
  rw [wave,ContinuousLinearMap.comp_apply,phase_formula]
  simp

lemma physical_phase (x p : Points n) :
    realWave n x (fun i => ((p i).1,-(p i).2)) =
      ↑(∑ i, mink (delta n x i) (p i)) * Complex.I := by
  rw [phase_formula]
  simp only [Cone.temporal,Cone.positional,LinearMap.coe_mk,AddHom.coe_mk,
    ← Finset.sum_add_distrib,dot_neg'',mink,sub_eq_add_neg]

def massClock (n : ℕ) : Form (Points n) := Cone.exponent n (clock n)

lemma clock_in (n : ℕ) : massClock n ∈ Residual.interior (Cone.cone n) :=
  Cone.damping (show clock n ∈ positive n from fun _ => zero_lt_one)

def base (s : ℝ) (x : Points n) : Points n := places n x + s • ranks n

lemma base_positive {s : ℝ} (hs : 0 < s) (x : Points n) :
    delta n (base s x) ∈ positive n := displaced hs x

lemma path_phase (s : ℝ) (x : Points n) :
    path (delta n (base s x)) (delta n (times n x)) (-Complex.I) =
      s • massClock n + realWave n x := by
  simp only [path,Residual.line,base,map_add,_root_.map_smul,rank_diffs,massClock,realWave,
    add_apply,ContinuousLinearMap.comp_apply,smul_apply]
  rw [add_comm _ (s • _),add_assoc]

lemma strict_base {s : ℝ} (hs : 0 < s) (x : Points n) :
    strict (delta n (base s x)) (delta n (times n x)) (-Complex.I) := by
  rw [strict,path_phase]
  have h : ∀ x p : Points n, (realWave n x p).re = 0 := by
    intro v p
    rw [phase_formula]
    simp
  exact Residual.translate_mem (Boundary.scale_interior (clock_in n) hs) h x

/-- Uniform regularization of all successive Euclidean time gaps. -/
def damped (W : Dist n) (s : ℝ) (x : Points n) :=
  ray W (delta n (base s x)) (delta n (times n x)) (-Complex.I)

lemma damped_apply (W : Dist n) (s : ℝ) (v : Events n) :
    damped W s (toPoints n v) = W (packet (Cone.cone n) (s • massClock n + wave n v)) := by
  rw [damped,ray,path_phase]
  rfl

lemma damped_cont (W : Dist n) {s : ℝ} (hs : 0 < s) :
    Continuous (damped W s) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact ray_cont W (x := fun y => delta n (base s y))
    (v := fun y => delta n (times n y))
    ((delta n).continuous.comp ((places n).continuous.add continuous_const))
    ((delta n).continuous.comp (times n).continuous) (strict_base hs x)

def localTest (x : H4) (k : ℕ) := Tensor.smoothBump (bump x k)

lemma product_local (a v : Events n) (k : ℕ) :
    productTest a k v = ∏ i, localTest (a i) k (v i) :=
  product_apply a k v

/-- Factorization for a product test. The condition on p and q is
the summation-by-parts identity for the physical momenta. -/
theorem factor_transform (φ : SchwartzMap (Events n) ℂ) (f : Fin n → Corr.SpaceTest)
    (he : ∀ v, φ v = ∏ i, f i (v i)) (p q : Points n)
    (h : ∀ x : Points n, (∑ i, mink (delta n x i) (p i)) = ∑ i, mink (x i) (q i)) :
    (∫ v, φ v * Complex.exp (wave n v (fun i => ((p i).1,-(p i).2)))) =
      ∏ i, Corr.forward (f i) (q i) := by
  let g (i : Fin n) (v : H4) := f i v * character (coords.symm v) (q i)
  simp only [Corr.forward_apply]
  rw [← integral_fintype_prod_eq_prod (ι := Fin n) (E := fun _ => H4) g]
  apply integral_congr_ae
  filter_upwards with v
  rw [he,wave,ContinuousLinearMap.comp_apply,physical_phase,h,Complex.ofReal_sum,
    Finset.sum_mul,Complex.exp_sum,← Finset.prod_mul_distrib]
  rfl

theorem weak (W : Dist n) (hs : Carriers.OnCompact (Cone.cone n) W)
    (φ : SchwartzMap (Events n) ℂ) (F : RawTest n)
    (hf : ∀ p, (∫ v, φ v * Complex.exp (wave n v p)) = F p) :
    Tendsto (fun s => ∫ v, φ v * damped W s (toPoints n v))
      (𝓝[>] (0:ℝ)) (𝓝 (W F)) := by
  simp only [damped_apply]
  exact Boundary.weak_limit volume φ (clock_in n) pure hf W hs (Cone.cone_closed n)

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
variable {n : ℕ}

/-- An oriented chart with a nonzero spatial part of its time axis. -/
structure Tilt where
  axis : Axis
  θ : ℝ
  bound : |θ| < π
  sine : 0 < Real.sin θ

namespace Tilt
variable (A : Tilt)

def quarter (a : Axis) : Tilt :=
  ⟨a,π/2,by rw [abs_of_pos (by positivity)]; linarith [Real.pi_pos],
    by rw [Real.sin_pi_div_two]; exact zero_lt_one⟩

def turn : Four →L[ℝ] Four := Pair.rotate A.axis A.θ
def move (n : ℕ) := lift n A.turn

def project (q : Four) := (A.turn q).1
def chamber (x : Points n) : Prop := ordered (A.move n x)

lemma project_eq (q : Four) :
    A.project q = Real.cos A.θ * q.1 + Real.sin A.θ * dot A.axis.e q.2 :=
  Pair.rotate_time _ _ _

lemma move_eq (x : Points n) : A.move n x = A.axis.rotate x A.θ := rfl

lemma open_chamber (n : ℕ) : IsOpen {x : Points n | A.chamber x} :=
  (order_open n).preimage (A.move n).continuous

lemma sorted (x : Points n) : A.chamber x ↔ StrictMono (A.project ∘ x) := Iff.rfl

lemma injective {x : Points n} (h : A.chamber x) : Injective x :=
  ((A.sorted x).mp h).injective.of_comp

def dummy : Four := (1,((1 - Real.cos A.θ) / Real.sin A.θ) • A.axis.e)

lemma dummy_project : A.project A.dummy = 1 := by
  rw [project_eq]
  simp only [dummy,dot_scale',A.axis.unit,mul_one]
  rw [mul_div_cancel₀ _ A.sine.ne']
  ring

lemma ready {x : Points n} (hx : ordered x) : gaps A.dummy x ∈ positive n :=
  (gaps_positive (a := A.dummy) zero_lt_one).mpr hx

lemma turned_ready {x : Points n} (ha : A.chamber x) :
    A.axis.rotate (gaps A.dummy x) A.θ ∈ positive n := by
  rw [← A.move_eq,move,lift_gaps]
  exact (gaps_positive (a := A.turn A.dummy) (by
    change 0 < A.project A.dummy
    rw [dummy_project]
    exact zero_lt_one)).mpr ha

/-- A chart always uses the same positive dummy gap in the turned frame. -/
def sheet (x : Points n) := gaps unitTime (A.move n x)

def tangent (n : ℕ) := (rel n).comp (A.move n)

lemma sheet_add (x y : Points n) (t : ℝ) :
    A.sheet (x + t • y) = A.sheet x + t • A.tangent n y := by
  rw [sheet,map_add,_root_.map_smul,gaps_add]
  rfl

lemma sheet_pos {x : Points n} : A.sheet x ∈ positive n ↔ A.chamber x :=
  gaps_positive (a := unitTime) zero_lt_one

lemma sheet_cont (n : ℕ) : Continuous (@sheet n A) :=
  (gaps_cont _ _).comp (A.move n).continuous

lemma sheet_analytic (x : Points n) : AnalyticAt ℝ A.sheet x :=
  (analyticAt_const (v := lead n unitTime)).add ((A.tangent n).analyticAt x)

lemma sheet_shift (v : Four) (x : Points n) : A.sheet (fun i => x i + v) = A.sheet x := by
  change gaps unitTime (fun i => A.turn (x i + v)) = _
  simp only [map_add,gaps_shift]
  rfl

lemma sheet_line (x y : Points n) (t : ℝ) :
    A.sheet (x + t • (y - x)) = A.sheet x + t • (A.sheet y - A.sheet x) := by
  rw [sheet_add,map_sub]
  simp only [sheet,gaps,add_sub_add_left_eq_sub]
  rfl

lemma chamber_shift (v : Four) (x : Points n) :
    A.chamber (fun i => x i + v) ↔ A.chamber x := by
  rw [← sheet_pos,← sheet_pos,sheet_shift]

end Tilt

/-- Nonparallel spatial axes, witnessed by a transverse displacement. -/
def Free (a b : Axis) := ∃ v : Space3, dot a.e v = 0 ∧ dot b.e v ≠ 0

lemma Free.solve {a b : Axis} (h : Free a b) (u v : ℝ) :
    ∃ y : Space3, dot a.e y = u ∧ dot b.e y = v := by
  obtain ⟨x,hx,hy⟩ := h
  refine ⟨u • a.e + ((v - u * dot b.e a.e) / dot b.e x) • x,?_⟩
  rw [dot_add',dot_scale',a.unit,dot_scale',hx,dot_add',dot_scale',dot_scale',
    div_mul_cancel₀ _ hy]
  constructor <;> ring

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def permute (π₁ : Perm n) : Points n →L[ℝ] Points n :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (π₁ i)

lemma chamber_inj {A : Tilt} {π₁ : Perm n} {x : Points n} (h : A.chamber (x ∘ π₁)) :
    Injective x := by
  intro i j he
  have he' : (x ∘ π₁) (π₁.symm i) = (x ∘ π₁) (π₁.symm j) := by simpa
  exact π₁.symm.injective (A.injective h he')

def Instant (x : Points n) : Prop := ∀ i, (x i).1 = 0

lemma instant_parts {x : Points n} (h : Instant x) :
    places n x = x ∧ times n x = 0 := by
  constructor <;> funext i
  · rw [places_apply,← h i]
  · rw [times_apply,h i]; rfl

lemma Instant.permute {x : Points n} (h : Instant x) (π₁ : Perm n) :
    Instant (x ∘ π₁) := fun i => h (π₁ i)

lemma ordered_rank (A : Tilt) (π₁ : Perm n) (v : Fin n → Space3)
    (h : ∀ i, dot A.axis.e (v i) = ((π₁.symm i).val : ℝ)) :
    A.chamber ((fun i => ((0:ℝ), v i)) ∘ π₁) := by
  rw [Tilt.sorted]
  intro i j hij
  simp only [comp_apply,Tilt.project_eq,h,Equiv.symm_apply_apply,mul_zero,zero_add]
  exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij) A.sine

/-- A common simultaneous tuple realizing any two specified permutations. -/
theorem witness {A B : Tilt} (h : Free A.axis B.axis) (p q : Perm n) :
    ∃ x : Points n, Instant x ∧ A.chamber (x ∘ p) ∧ B.chamber (x ∘ q) := by
  choose v h₁ h₂ using fun i => h.solve ((p.symm i).val:ℝ) ((q.symm i).val:ℝ)
  exact ⟨fun i => (0,v i),fun _ => rfl,ordered_rank A p v h₁,ordered_rank B q v h₂⟩

end TensorWightman.QFT.Multi
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Multi
open Profile Tube
open Pairing Wightman
open Corr (SpaceTest)
variable {n : ℕ}

def spacelike (x : Points n) := ∀ i j, i ≠ j → mink (x i - x j) (x i - x j) < 0

lemma open_spacelike (n : ℕ) : IsOpen {x : Points n | spacelike x} := by
  simp only [spacelike,ofPred_forall]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt ?_ continuous_const
  simp only [mink,dot,Prod.fst_sub,Prod.snd_sub]
  fun_prop

lemma Instant.spacelike {x : Points n} (h : Instant x) (hi : Injective x) : spacelike x := by
  intro i j hij
  by_contra! ha
  let v := x i - x j
  have ht : v.1 = 0 := by simp [v,h i,h j]
  change 0 ≤ mink v v at ha
  simp only [mink,dot,ht] at ha
  have h₁ : v.2.1 = 0 := by nlinarith [sq_nonneg v.2.2.1,sq_nonneg v.2.2.2]
  have h₂ : v.2.2.1 = 0 := by nlinarith [sq_nonneg v.2.1,sq_nonneg v.2.2.2]
  have h₃ : v.2.2.2 = 0 := by nlinarith [sq_nonneg v.2.1,sq_nonneg v.2.2.1]
  exact hij (hi (sub_eq_zero.mp (show v = 0 from
    Prod.ext ht (Prod.ext h₁ (Prod.ext h₂ h₃)))))

lemma localized {a v : H4} {k : ℕ} (h : v ∈ tsupport (localTest a k)) :
    dist v a ≤ 1 / (k + 1 : ℝ) := by
  have hm := Tensor.bump_support (bump a k) h
  rw [(bump a k).tsupport_normed_eq] at hm
  exact Metric.mem_closedBall.mp hm

lemma local_separate {v w : Four} (h : mink (v - w) (v - w) < 0) :
    ∀ᶠ k in atTop, Separate (adapt (localTest (coords v) k)) (adapt (localTest (coords w) k)) := by
  have h₁ : Tensor.Spacelike (coords v - coords w) := by
    change mink (coords.symm _) (coords.symm _) < 0
    rwa [← map_sub,coords.symm_apply_apply]
  have hc : Continuous (fun p : H4 × H4 => p.1 - p.2) := continuous_fst.sub continuous_snd
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp
    ((Corr.open_space.preimage hc).mem_nhds (x := (coords v,coords w)) h₁)
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hr)] with k hk
  apply separate
  intro p hp q hq
  apply hb (a := (p,q))
  rw [Metric.mem_ball,Prod.dist_eq]
  exact (max_le (localized hp) (localized hq)).trans_lt hk

def localizedTests (x : Points n) (k : ℕ) (i : Fin n) := adapt (localTest (coords (x i)) k)

lemma all_separate {x : Points n} (h : spacelike x) :
    ∀ᶠ k in atTop, ∀ i j, i ≠ j → Separate (localizedTests x k i) (localizedTests x k j) :=
  eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_all.mpr fun hij => local_separate (h i j hij)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} (W : Wightman.System d L) (i : Fin n → L)

lemma perm_word (f : Fin n → SpaceTest)
    (h : ∀ j k, j ≠ k → Separate (f j) (f k)) {l m : List (Fin n)} (hp : l.Perm m) :
    word W.field W.Ω (l.map (fun j => (i j,f j))) =
      word W.field W.Ω (m.map (fun j => (i j,f j))) := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [List.map,word,ih]
  | swap x y t =>
    by_cases he : y = x
    · rw [he]
    exact W.locality (i y) (i x) (f y) (f x) (h y x he)
      (word W.field W.Ω (t.map (fun j => (i j,f j))))
  | trans _ _ ha hb => exact ha.trans hb

lemma perm_letters (f : Fin n → SpaceTest)
    (h : ∀ j k, j ≠ k → Separate (f j) (f k)) (p : Perm n) :
    W.letters (i ∘ p) (f ∘ p) = W.letters i f := by
  have he := perm_word W i f h (Equiv.Perm.ofFn_comp_perm p id)
  rw [List.map_ofFn,List.map_ofFn] at he
  exact he

def originalValue (x : Points n) (k : ℕ) := ⟪d.o.Ω,(W.letters i (localizedTests x k) : E)⟫_ℂ

lemma perm_original {x : Points n} (h : spacelike x) (p : Perm n) :
    originalValue W (i ∘ p) (x ∘ p) =ᶠ[atTop] originalValue W i x := by
  filter_upwards [all_separate h] with k hk
  have he := perm_letters W i (localizedTests x k) hk p
  change ⟪d.o.Ω,(W.letters (i ∘ p) (localizedTests x k ∘ p) : E)⟫_ℂ = _
  rw [he]
  rfl

end TensorWightman.QFT.Multi
end
end
