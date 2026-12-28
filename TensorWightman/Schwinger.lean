module

public import TensorWightman.Euclidean
public import TensorWightman.Representation

@[expose] public section

/-! Approximation, reflection positivity and analytic Euclidean functions. -/
section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Multi
open Profile Tube
open Fields (Args)
variable {n m l : ℕ} {Tag : Type} {r : Tag → ℕ}

lemma full_pos {x : Points n} (h : delta n x ∈ positive n) : x ∈ positive n := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    have h₀ : 0 < (x 0).1 := by
      rw [delta_first] at h
      simpa only [gaps_zero] using! h 0
    intro i
    exact h₀.trans_le ((jump_ordered h).monotone (Fin.zero_le i))

lemma strict_upper (u : Fin n → Args r) {x : Points n} (h : delta n x ∈ positive n) :
    Upper (pack u x) := by
  rw [upper_pack]
  exact ⟨fun i j he => (jump_ordered h).injective (congrArg Prod.fst he),full_pos h⟩

lemma full_strict {x : Points n} (h : x ∈ positive n) (ho : ordered x) :
    delta n x ∈ positive n := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    rw [delta_first]
    exact (gaps_positive (h 0)).mpr ho

lemma pos_upper (n : ℕ) : IsOpen {x : Points n | Injective x ∧ x ∈ positive n} := by
  have h : IsOpen {x : Points n | Injective x} := by
    have he : {x : Points n | Injective x} =
        {x | ∀ i j, i ≠ j → x i ≠ x j} :=
      Set.ext fun _ => ⟨fun hx _ _ => hx.ne,fun h i j he => by_contra fun hn => h i j hn he⟩
    rw [he]
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_ne_fun (continuous_apply i) (continuous_apply j)
  exact h.inter (positive_open n)

lemma positive_sort {x : Points n} (h : x ∈ positive n)
    (hi : Injective (fun i => (x i).1)) :
    ∃ p : Perm n, delta n (x ∘ p) ∈ positive n := by
  obtain ⟨p,hp⟩ := sort_values hi
  exact ⟨p,full_strict (fun i => h (p i)) hp⟩

def stagger (x : Points n) (t : ℝ) := x + t • ranks n

lemma stagger_tendsto (x : Points n) :
    Tendsto (stagger x) (𝓝[>] 0) (𝓝 x) := by
  have hc : Continuous (stagger x) := continuous_const.add (continuous_id.smul continuous_const)
  simpa only [stagger,zero_smul,add_zero] using! (hc.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))

lemma stagger_strict {x : Points n} (h : x ∈ positive n) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ p : Perm n, delta n (stagger x t ∘ p) ∈ positive n := by
  have hc : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j →
      (stagger x t i).1 ≠ (stagger x t j).1 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases he : (x i).1 = (x j).1
    · filter_upwards [self_mem_nhdsWithin] with t ht hij
      simp only [stagger,Pi.add_apply,Pi.smul_apply,Prod.fst_add,Prod.smul_fst,ranks,he,
        smul_eq_mul,ne_eq,add_right_inj]
      intro he'
      have hi := mul_left_cancel₀ (show 0 < t from ht).ne' he'
      exact hij (Fin.ext (Nat.cast_injective (add_right_cancel hi)))
    have hne : ∀ᶠ y : Points n in 𝓝 x, (y i).1 ≠ (y j).1 :=
      (isOpen_ne_fun (continuous_fst.comp (continuous_apply i))
        (continuous_fst.comp (continuous_apply j))).mem_nhds he
    filter_upwards [(stagger_tendsto x).eventually hne] with t ht _
    exact ht
  filter_upwards [hc,(stagger_tendsto x).eventually ((positive_open n).eventually_mem h)]
    with t ht ht'
  exact positive_sort ht' (fun i j he => by_contra fun hn => ht i j hn he)

def nearby (x : Points n) (k : ℕ) := stagger x (1 / ((k:ℝ)+1))
lemma small : Tendsto (fun k : ℕ => 1 / ((k:ℝ)+1)) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall fun k => show 0 < 1 / ((k:ℝ)+1) by positivity⟩

lemma nearby_tends (x : Points n) : Tendsto (nearby x) atTop (𝓝 x) :=
  (stagger_tendsto x).comp small

lemma nearby_strict {x : Points n} (h : x ∈ positive n) :
    ∀ᶠ k in atTop, ∃ p : Perm n, delta n (nearby x k ∘ p) ∈ positive n :=
  small.eventually (stagger_strict h)

lemma join_cont (D : Lists.Cut n m l) : Continuous (fun p : Points n × Points m =>
    D.join p.1 p.2) := D.split.symm.continuous

lemma rt_cont (n : ℕ) : Continuous (fun x : Points n => Corr.rt ∘ x) := by
  apply continuous_pi
  intro i
  simp only [comp_apply,Corr.rt]
  fun_prop

end TensorWightman.QFT.Multi

namespace TensorWightman.QFT.Wightman.Multiplet
open Profile Tube
open Multi
open Fields (Args turn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ} (M : Wightman.Multiplet W r)
variable {m : ℕ}

lemma evaluate_cont (hw : W.Fixed) (u : Fin n → Args r) (v : Fin m → Args r)
    {x : Points n} {y : Points m} (h : Simple (pack u x + pack v y)) :
    ContinuousAt (fun p : Points n × Points m => M.evaluate (pack u p.1 + pack v p.2)) (x,y) := by
  let D := Lists.Cut.atLength n m
  rw [← pack_join D,simple_pack] at h
  simp only [M.evaluate_add hw]
  exact (M.schwinger_cont hw (D.join u v) h).comp (x := (x,y))
    (f := fun p : Points n × Points m => D.join p.1 p.2) (join_cont D).continuousAt

lemma doubled_cont (hw : W.Fixed) (u : Fin n → Args r) (v : Fin m → Args r)
    {x : Points n} {y : Points m} (hx : Upper (pack u x)) (hy : Upper (pack v y)) :
    ContinuousAt (fun p : Points n × Points m =>
      M.evaluate (theta (pack u p.1) + pack v p.2)) (x,y) := by
  have he := hx.separate hy
  rw [theta_pack] at he
  simp only [theta_pack]
  let f : Points n × Points m → Points n × Points m := fun p => (Corr.rt ∘ p.1,p.2)
  have hf : Continuous f := ((rt_cont n).comp continuous_fst).prodMk continuous_snd
  have hg := M.evaluate_cont hw (Fields.T ∘ Fields.adj ∘ u) v
    (x := Corr.rt ∘ x) (y := y) he
  exact hg.comp (f := f) (x := (x,y)) hf.continuousAt

/-- A state realized by a strictly ordered word in some enumeration. -/
def StrictState (F : Config r) (z : E) : Prop :=
  ∃ (n : ℕ) (u : Fin n → Args r) (x : Points n),
    F = pack u x ∧ delta n x ∈ positive n ∧ z = M.state u (delta n x)

lemma StrictState.upper {M : Multiplet W r} {F : Config r} {z : E}
    (h : M.StrictState F z) : Upper F := by
  obtain ⟨_,u,_,rfl,hx,_⟩ := h
  exact strict_upper u hx

lemma strict_gram (hw : W.Fixed) {F G : Config r} {z w : E}
    (h : M.StrictState F z) (g : M.StrictState G w) :
    ⟪z,w⟫_ℂ = M.evaluate (theta F + G) := by
  obtain ⟨_,u,_,rfl,hx,rfl⟩ := h
  obtain ⟨_,v,_,rfl,hy,rfl⟩ := g
  exact (M.gram_config hw u v hx hy).symm

/-- Point labels stay fixed. The order at each approximating tuple may
vary independently of the limiting time ties. -/
def Approx (F : Config r) (z : ℕ → E) : Prop :=
  ∃ (n : ℕ) (u : Fin n → Args r) (x : Points n) (X : ℕ → Points n),
    F = pack u x ∧ Tendsto X atTop (𝓝 x) ∧
      ∀ᶠ k in atTop, M.StrictState (pack u (X k)) (z k)

theorem approximate {F : Config r} (h : Upper F) : ∃ z : ℕ → E, M.Approx F z := by
  classical
  obtain ⟨n,u,x,rfl⟩ := represent F
  let P (k : ℕ) (p : Perm n) := delta n (nearby x k ∘ p) ∈ positive n
  let π₁ (k : ℕ) : Perm n := if h : ∃ p, P k p then h.choose else Equiv.refl _
  refine ⟨fun k => M.state (u ∘ π₁ k) (delta n (nearby x k ∘ π₁ k)),n,u,x,
    nearby x,rfl,nearby_tends x,?_⟩
  filter_upwards [nearby_strict (upper_pack.mp h).2] with k hk
  refine ⟨n,u ∘ π₁ k,nearby x k ∘ π₁ k,(pack_perm _ _ _).symm,?_,rfl⟩
  have hp : ∃ p, P k p := hk
  rw [show π₁ k = hp.choose from dite_eq_left hp]
  exact hp.choose_spec

theorem approximate_gram (hw : W.Fixed) {F G : Config r} (hf : Upper F) (hg : Upper G)
    {z w : ℕ → E} (ha : M.Approx F z) (hb : M.Approx G w) :
    Tendsto (fun p : ℕ × ℕ => ⟪z p.1,w p.2⟫_ℂ)
      atTop (𝓝 (M.evaluate (theta F + G))) := by
  obtain ⟨n,u,x,X,rfl,hx,hX⟩ := ha
  obtain ⟨m,v,y,Y,rfl,hy,hY⟩ := hb
  rw [← prod_atTop_atTop_eq]
  have hx' := hx.comp (tendsto_fst (g := atTop (α := ℕ)))
  have hy' := hy.comp (tendsto_snd (f := atTop (α := ℕ)))
  have ht := (M.doubled_cont hw u v hf hg).tendsto.comp (hx'.prodMk_nhds hy')
  apply ht.congr'
  filter_upwards [tendsto_fst.eventually hX,tendsto_snd.eventually hY] with p hp hq
  exact (M.strict_gram hw hp hq).symm

theorem norm_limit (hw : W.Fixed) {F : Config r} (h : Upper F)
    {z : ℕ → E} (ha : M.Approx F z) :
    Reflection.KernelLimit z (M.evaluate (theta F + F)) :=
  M.approximate_gram hw h h ha ha

end TensorWightman.QFT.Wightman.Multiplet
end
end

section
/-! Canonical positive-time vectors, including ties. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Wightman.Multiplet
open Profile Tube
open Multi
open Fields (Args turn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ} (M : Wightman.Multiplet W r)

open scoped Classical

/-- Hilbert vector of any positive-time configuration of distinct events.
The value on an inadmissible configuration is only a totalization. -/
def os (F : Config r) : E :=
  if h : Upper F then Reflection.limit (M.approximate h).choose else 0

theorem os_limit_gram (hw : W.Fixed) {F G : Config r} (hf : Upper F) (hg : Upper G)
    {z w : ℕ → E} (ha : M.Approx F z) (hb : M.Approx G w) :
    ⟪Reflection.limit z,Reflection.limit w⟫_ℂ = M.evaluate (theta F + G) := by
  apply tendsto_nhds_unique ((M.norm_limit hw hf ha).tends.inner (M.norm_limit hw hg hb).tends)
  exact (M.approximate_gram hw hf hg ha hb).comp tendsto_atTop_diagonal

theorem os_gram (hw : W.Fixed) {F G : Config r} (hf : Upper F) (hg : Upper G) :
    ⟪M.os F,M.os G⟫_ℂ = M.evaluate (theta F + G) := by
  rw [os,dite_eq_left hf,os,dite_eq_left hg]
  exact M.os_limit_gram hw hf hg (M.approximate hf).choose_spec (M.approximate hg).choose_spec

theorem os_tends (hw : W.Fixed) {F : Config r} (h : Upper F)
    {z : ℕ → E} (ha : M.Approx F z) : Tendsto z atTop (𝓝 (M.os F)) := by
  rw [os,dite_eq_left h]
  have hb := (M.approximate h).choose_spec
  have he : Reflection.limit z = Reflection.limit (M.approximate h).choose := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [inner_sub_left,inner_sub_right,inner_sub_right,M.os_limit_gram hw h h ha ha,
      M.os_limit_gram hw h h ha hb,M.os_limit_gram hw h h hb ha,M.os_limit_gram hw h h hb hb]
    ring
  rw [← he]
  exact (M.norm_limit hw h ha).tends

theorem os_strict (hw : W.Fixed) {F : Config r} {z : E} (h : M.StrictState F z) :
    M.os F = z := by
  have ha : M.Approx F (fun _ => z) := by
    obtain ⟨n,u,x,rfl,hx,rfl⟩ := h
    exact ⟨n,u,x,fun _ => x,rfl,tendsto_const_nhds,
      Eventually.of_forall fun _ => ⟨n,u,x,rfl,hx,rfl⟩⟩
  exact tendsto_nhds_unique (M.os_tends hw h.upper ha) tendsto_const_nhds

theorem os_pack (hw : W.Fixed) (u : Fin n → Args r) {x : Points n}
    (hx : delta n x ∈ positive n) :
    M.os (pack u x) = M.state u (delta n x) :=
  M.os_strict hw ⟨n,u,x,rfl,hx,rfl⟩

/-- Norm continuity follows from the two independent copies of the kernel. -/
theorem os_cont (hw : W.Fixed) (u : Fin n → Args r) {x : Points n}
    (hx : Upper (pack u x)) :
    ContinuousAt (fun y => M.os (pack u y)) x := by
  have hh := (M.doubled_cont hw u u hx hx).tendsto
  have he : ∀ᶠ y in 𝓝 x, Upper (pack u y) := by
    simp only [upper_pack]
    exact (pos_upper n).eventually_mem (upper_pack.mp hx)
  have ht := hh.comp (tendsto_id.prodMk_nhds tendsto_id)
  have hc := hh.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)
  have ht' := Complex.continuous_re.continuousAt.tendsto.comp ht
  have hc' := Complex.continuous_re.continuousAt.tendsto.comp hc
  have hf := ((ht'.sub (hc'.const_mul 2)).add_const (M.evaluate
    (theta (pack u x) + pack u x)).re).sqrt
  simp only [show ∀ t : ℝ, t - 2*t + t = 0 from fun t => by ring,Real.sqrt_zero] at hf
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply hf.congr'
  filter_upwards [he] with y hy
  change Real.sqrt ((M.evaluate (theta (pack u y) + pack u y)).re -
    2*(M.evaluate (theta (pack u y) + pack u x)).re +
    (M.evaluate (theta (pack u x) + pack u x)).re) = _
  rw [← M.os_gram hw hy hy,← M.os_gram hw hy hx,← M.os_gram hw hx hx]
  change Real.sqrt (RCLike.re ⟪M.os (pack u y),M.os (pack u y)⟫_ℂ -
    2*RCLike.re ⟪M.os (pack u y),M.os (pack u x)⟫_ℂ +
    RCLike.re ⟪M.os (pack u x),M.os (pack u x)⟫_ℂ) = _
  rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq,← norm_sub_sq (𝕜 := ℂ),
    Real.sqrt_sq (norm_nonneg _)]

lemma empty_point (i : Fin 0 → L) (y : Points 0) : W.point i y = (W.Ω : E) := by
  let f : Fin 0 → Modulation.Test := Fin.elim0
  have hp : y ∈ positive 0 := fun j => Fin.elim0 j
  have he : Residual.packet (Cone.cone 0) (Cone.exponent 0 y) =
      System.flip 0 (Lists.elementary f) := by
    ext p
    have hz : p = 0 := Subsingleton.elim _ _
    subst p
    have h0 : 0 ∈ Cone.cone 0 := fun j => Fin.elim0 j
    have h := (Residual.packet_near (Cone.damping hp) h0).eq_of_nhds
    change _ = Lists.simple f ((Lists.gaps 0).symm (System.lower 0 0))
    rw [h,map_zero,Complex.exp_zero,Lists.simple_eval]
    simp
  rw [System.point,Cone.atPoint,he,W.on_products,W.empty_letters]

lemma upper_empty : Upper (0 : Config r) := by simp [Upper,Simple]

theorem os_empty (hw : W.Fixed) : M.os 0 = (W.Ω : E) := by
  let u : Fin 0 → Args r := Fin.elim0
  have h : delta 0 0 ∈ positive 0 := fun i => Fin.elim0 i
  rw [← pack_zero u 0,M.os_pack hw u h]
  exact empty_point _ _

theorem vacuum_eval (hw : W.Fixed) {F : Config r} (h : Upper F) :
    ⟪(W.Ω : E),M.os F⟫_ℂ = M.evaluate F := by
  rw [← M.os_empty hw,M.os_gram hw upper_empty h,theta,change_zero,zero_add]

theorem eval_reflect (hw : W.Fixed) {F : Config r} (h : Upper F) :
    M.evaluate (theta F) = conj (M.evaluate F) := by
  rw [← M.vacuum_eval hw h,inner_conj_symm,← M.os_empty hw,
    M.os_gram hw h upper_empty,add_zero]

end TensorWightman.QFT.Wightman.Multiplet
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Multi
open Profile Tube

variable {n : ℕ} {Tag : Type} {r : Tag → ℕ} {F G : Config r}

lemma mem_change {f : Fields.Args r → Fields.Args r} {g : Four → Four}
    {e : Fields.Args r × Four} :
    e ∈ change f g F ↔ ∃ z ∈ F, (f z.1,g z.2) = e := Multiset.mem_map

lemma Simple.translate (h : Simple F) (v : Four) : Simple (Multi.translate v F) :=
  h.change _ (g := fun x => x+v) (fun _ _ => add_right_cancel)

end TensorWightman.QFT.Multi

end
end

section
/-! Two commuting conjugate reflections on labeled configurations. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Multi
open Profile Tube
open Fields (Args)
open Pairing
variable {n : ℕ} {Tag : Type} {r : Tag → ℕ} {F G : Config r} {a : Axis}

lemma change_id (F : Config r) : change id id F = F := by
  change Multiset.map id F = F
  rw [Multiset.map_id]

lemma rt_twice (x : Four) : Corr.rt (Corr.rt x) = x := by simp [Corr.rt]

lemma rx_twice (a : Axis) (x : Four) : Corr.rx a (Corr.rx a x) = x := by
  apply Prod.ext
  · rfl
  · change (Corr.rx a x).2 - (2 * dot a.e (Corr.rx a x).2) • a.e = _
    rw [Corr.rx_dot,mul_neg,neg_smul,sub_neg_eq_add]
    exact sub_add_cancel _ _

lemma theta_theta (F : Config r) : theta (theta F) = F := by
  rw [theta,theta,change_comp]
  refine Eq.trans ?_ (change_id F)
  apply congrArg₂ (fun f g => change f g F) <;> funext u
  · exact Wightman.reflect_twice _
  · exact rt_twice _

lemma rho_rho (a : Axis) (F : Config r) : rho a (rho a F) = F := by
  rw [rho,rho,change_comp]
  suffices ((Fields.X a ∘ Fields.adj) ∘ (Fields.X a ∘ Fields.adj)) =
      (id : Args r → _) by
    rw [this,show Corr.rx a ∘ Corr.rx a = id from funext (rx_twice a),change_id]
  funext u
  simp [Fields.X,Fields.act,Fields.adj,Pol.adj_X,Pol.adj_adj,Pol.reflection_axis]

lemma rho_add (a : Axis) (F G : Config r) :
    rho a (F+G) = rho a F + rho a G := change_add _ _ _ _
lemma orient_add (a : Axis) (F G : Config r) :
    orient a (F+G) = orient a F + orient a G := change_add _ _ _ _

lemma rho_theta (a : Axis) (F : Config r) : rho a (theta F) = theta (rho a F) := by
  unfold rho theta
  rw [change_comp,change_comp]
  apply congrArg₂ (fun f g => change f g F) <;> funext u
  · simp [Fields.X,Fields.T,Fields.act,Fields.adj,Pol.adj_X,Pol.adj_T,Pol.adj_adj,Pol.reflection_comm]
  · rfl

lemma rho_time (a : Axis) (s : ℝ) (F : Config r) :
    rho a (translate (s,0) F) = translate (s,0) (rho a F) := by
  unfold rho translate
  rw [change_comp,change_comp]
  apply congrArg (fun g => change (Fields.X a ∘ Fields.adj) g F)
  funext u
  simp [Corr.rx]

lemma theta_space (b : Space3) (F : Config r) :
    theta (translate (0,b) F) = translate (0,b) (theta F) := by
  unfold theta translate
  rw [change_comp,change_comp]
  apply congrArg (fun g => change (Fields.T ∘ Fields.adj) g F)
  funext u
  simp [Corr.rt]

lemma theta_orient (a : Axis) (F : Config r) :
    theta (orient a F) = orient a (rho a F) := by
  unfold theta orient rho
  rw [change_comp,change_comp]
  apply congrArg₂ (fun f g => change f g F) <;> funext u
  · apply (show Injective (Fields.turn a (π/2) : Args r → _) from
      (show LeftInverse (Corr.toTime a) _ from fun i => by
        change Fields.turn a _ (Fields.turn a _ i) = _
        rw [Fields.turn_sum,neg_add_cancel,Fields.turn_zero]).injective)
    simp only [comp_apply,(Fields.reflected _ _).2.1,Corr.toTime_inv]
  · exact (Corr.quarter_rx a u).symm

lemma quarter_inj (a : Axis) : Injective (Corr.quarter a) := by
  apply (show LeftInverse (Pair.rotate a (-(π/2))) (Corr.quarter a) from ?_).injective
  intro x
  rw [Corr.quarter,Pair.rotate_add,neg_add_cancel,Pair.rotate_zero]

lemma Simple.theta (h : Simple F) : Simple (Multi.theta F) :=
  h.change _ (g := Corr.rt) (Involutive.injective rt_twice)

lemma Simple.rho (h : Simple F) (a : Axis) : Simple (Multi.rho a F) :=
  h.change _ (g := Corr.rx a) (Involutive.injective (rx_twice a))

lemma Upper.rho (h : Upper F) (a : Axis) : Upper (Multi.rho a F) := by
  refine ⟨h.1.rho _,fun z hz => ?_⟩
  obtain ⟨e,he,rfl⟩ := mem_change.mp hz
  exact h.2 e he

lemma Simple.orient (h : Simple F) (a : Axis) : Simple (Multi.orient a F) :=
  h.change _ (quarter_inj a)

def Ahead (a : Axis) (F : Config r) := Simple F ∧ ∀ z ∈ F, 0 < dot a.e z.2.2
def Behind (a : Axis) (F : Config r) := Simple F ∧ ∀ z ∈ F, dot a.e z.2.2 < 0

lemma Ahead.upper (h : Ahead a F) : Upper (orient a F) := by
  refine ⟨h.1.orient _,fun z hz => ?_⟩
  obtain ⟨e,he,rfl⟩ := mem_change.mp hz
  change 0 < (Corr.quarter a e.2).1
  rw [Corr.quarter_time]
  exact h.2 e he

lemma Ahead.behind (h : Ahead a F) : Behind a (rho a F) := by
  refine ⟨h.1.rho _,fun z hz => ?_⟩
  obtain ⟨e,he,rfl⟩ := mem_change.mp hz
  change dot a.e (Corr.rx a e.2).2 < 0
  rw [Corr.rx_dot]
  exact neg_neg_of_pos (h.2 e he)

lemma Behind.ahead (h : Behind a F) : Ahead a (rho a F) := by
  refine ⟨h.1.rho _,fun z hz => ?_⟩
  obtain ⟨e,he,rfl⟩ := mem_change.mp hz
  change 0 < dot a.e (Corr.rx a e.2).2
  rw [Corr.rx_dot]
  exact neg_pos.mpr (h.2 e he)

lemma Behind.separate (h : Behind a F) (g : Ahead a G) : Simple (F + G) := by
  refine h.1.add g.1 (fun u hu v hv he => ?_)
  have ht := h.2 u hu
  rw [he] at ht
  exact lt_asymm ht (g.2 v hv)

lemma Behind.theta (h : Behind a F) : Behind a (Multi.theta F) := by
  refine ⟨h.1.theta,fun z hz => ?_⟩
  obtain ⟨e,he,rfl⟩ := mem_change.mp hz
  exact h.2 e he

lemma Behind.shift (h : Behind a F) (s : ℝ) : Behind a (translate (s,0) F) := by
  refine ⟨h.1.translate _,fun z hz => ?_⟩
  obtain ⟨e,he,rfl⟩ := mem_change.mp hz
  change dot a.e (e.2.2 + 0) < 0
  rw [add_zero]
  exact h.2 e he

lemma Behind.merge (h : Behind a F) (g : Behind a G) (k : Simple (F + G)) :
    Behind a (F + G) := by
  refine ⟨k,fun z hz => ?_⟩
  exact (Multiset.mem_add.mp hz).elim (h.2 z) (g.2 z)

lemma Upper.merge (h : Upper F) (g : Upper G) (k : Simple (F + G)) :
    Upper (F + G) := by
  refine ⟨k,fun z hz => ?_⟩
  exact (Multiset.mem_add.mp hz).elim (h.2 z) (g.2 z)

end TensorWightman.QFT.Multi

namespace TensorWightman.QFT.Wightman.Multiplet
open Profile Tube
open Multi
open Fields (Args turn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ} (M : Wightman.Multiplet W r)

variable {a : Axis} {F G : Config r}

lemma evaluate_orient (hw : W.Fixed) (a : Axis) (h : Simple F) :
    M.evaluate (orient a F) = M.evaluate F := by
  obtain ⟨n,u,x,rfl⟩ := represent F
  rw [orient,change_pack,M.evaluate_pack hw,M.evaluate_pack hw]
  exact (M.schwinger_rotate hw a (π/2) (Corr.toTime a ∘ u) (simple_pack.mp h)).trans
    (congrArg (fun v => M.schwinger v x) (funext fun i => Corr.toTime_inv a (u i)))

/-- Quantization with respect to a spatial normal. -/
def axisState (a : Axis) (F : Config r) := M.os (orient a F)

theorem axis_gram (hw : W.Fixed) (hf : Ahead a F) (hg : Ahead a G) :
    ⟪M.axisState a F,M.axisState a G⟫_ℂ = M.evaluate (rho a F + G) := by
  rw [axisState,axisState,M.os_gram hw hf.upper hg.upper,theta_orient,
    ← orient_add,M.evaluate_orient hw a (hf.behind.separate hg)]

/-- The left slot is already reflected into the positive half-space. -/
theorem across (hw : W.Fixed) (hf : Behind a F) (hg : Ahead a G) :
    ⟪M.axisState a (rho a F),M.axisState a G⟫_ℂ = M.evaluate (F + G) := by
  rw [M.axis_gram hw hf.ahead hg,rho_rho]

end TensorWightman.QFT.Wightman.Multiplet
end
end

section
/-! Pass to the polynomial domain and derive strong continuity from vacuum distributions. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Wightman
open Profile
open Corr (SpaceTest)
open Flux (Ix)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E}

/-- Bosonic field data on any common invariant domain containing the
vacuum polynomial vectors as a dense family. Continuity is only imposed
on scalar vacuum distributions with one free Schwartz test at a time.
Locality is only imposed on compactly supported pairs. -/
structure FieldsOn (d : Last.Data E) (L : Type) [AddCommGroup L] [Module ℂ L] where
  domain : Submodule ℂ E
  vacuum : d.o.Ω ∈ domain
  field : L →ₗ[ℂ] SpaceTest →ₗ[ℂ] domain →ₗ[ℂ] domain
  adjointLabel : L →ₛₗ[starRingEnd ℂ] L
  cyclic : Dense (Submodule.span ℂ
    (range (fun l => (word field ⟨d.o.Ω,vacuum⟩ l : E))) : Set E)
  tempered : ∀ (l r : List (L × SpaceTest)) (i : L),
    Continuous (fun f => ⟪d.o.Ω,(word field ⟨d.o.Ω,vacuum⟩ (l ++ (i,f) :: r) : E)⟫_ℂ)
  adjoint : ∀ i f (u v : domain),
    ⟪(field i f u : E),(v : E)⟫_ℂ = ⟪(u : E),(field (adjointLabel i) (Corr.adj f) v : E)⟫_ℂ
  onLabels : d.M.G → L ≃ₗ[ℂ] L
  onTests : d.M.G → SpaceTest → SpaceTest
  pullback : ∀ g f x, onTests g f x =
    f (((d.M.coordinates g).1.val⁻¹).val (x - (d.M.coordinates g).2))
  invariant : ∀ g, MapsTo (d.M.onStates g) (domain : Set E) domain
  fixes : ∀ g, d.M.onStates g d.o.Ω = d.o.Ω
  covariance : ∀ g i f (v : domain),
    d.M.onStates g (field i f v : E) =
      (field (onLabels g i) (onTests g f) ⟨d.M.onStates g v,invariant g v.2⟩ : E)
  locality : ∀ i j (f g : SpaceTest), HasCompactSupport ⇑f → HasCompactSupport ⇑g → Separate f g →
    ∀ v : domain, field i f (field j g v) = field j g (field i f v)

namespace FieldsOn
variable (F : FieldsOn d L)

def polynomial (l : List (L × SpaceTest)) := word F.field ⟨d.o.Ω,F.vacuum⟩ l

def core : Submodule ℂ E :=
  Submodule.span ℂ (range (fun l => (F.polynomial l : E)))

lemma in_core (l : List (L × SpaceTest)) : (F.polynomial l : E) ∈ F.core :=
  Submodule.subset_span ⟨l,rfl⟩

lemma omega_core : d.o.Ω ∈ F.core := F.in_core []

lemma core_le : F.core ≤ F.domain :=
  Submodule.span_le.mpr (by rintro _ ⟨l,rfl⟩; exact (F.polynomial l).property)

def insert : F.core →ₗ[ℂ] F.domain := Submodule.inclusion F.core_le

def cyclicWord (l : List (L × SpaceTest)) : F.core := ⟨_,F.in_core l⟩

lemma induction_core (p : F.core → Prop)
    (hword : ∀ l, p (F.cyclicWord l)) (hz : p 0)
    (ha : ∀ x y, p x → p y → p (x+y)) (hc : ∀ c : ℂ, ∀ x, p x → p (c • x)) (x : F.core) :
    p x := by
  have hp : ∃ h : (x : E) ∈ F.core, p ⟨x,h⟩ := by
    refine TensorWightman.span_induction (p := fun v => ∃ h : v ∈ F.core, p ⟨v,h⟩) x.2 ?_ ?_ ?_ ?_
    · rintro _ ⟨l,rfl⟩
      exact ⟨F.in_core l,hword l⟩
    · exact ⟨F.core.zero_mem,hz⟩
    · rintro a b ⟨h,h'⟩ ⟨k,k'⟩
      exact ⟨F.core.add_mem h k,ha _ _ h' k'⟩
    · rintro c a ⟨h,h'⟩
      exact ⟨F.core.smul_mem c h,hc c _ h'⟩
  exact hp.choose_spec

lemma insert_cyclic (l : List (L × SpaceTest)) : F.insert (F.cyclicWord l) = F.polynomial l :=
  rfl

lemma core_field (i : L) (f : SpaceTest) (x : F.core) :
    (F.field i f (F.insert x) : E) ∈ F.core := by
  refine F.induction_core (fun y => (F.field i f (F.insert y) : E) ∈ F.core) ?_ ?_ ?_ ?_ x
  · intro l
    exact F.in_core ((i,f) :: l)
  · simp
  · intro a b ha hb
    rw [map_add,map_add]
    exact F.core.add_mem ha hb
  · intro c a ha
    rw [_root_.map_smul,_root_.map_smul]
    exact F.core.smul_mem c ha

def restrictedAt (i : L) (f : SpaceTest) : F.core →ₗ[ℂ] F.core where
  toFun x := ⟨_,F.core_field i f x⟩
  map_add' x y := by
    apply Subtype.ext
    change (F.field i f (F.insert (x+y)) : E) =
      (F.field i f (F.insert x) + F.field i f (F.insert y) : F.domain).val
    rw [map_add,map_add]
  map_smul' c x := by
    apply Subtype.ext
    change (F.field i f (F.insert (c • x)) : E) = (c • F.field i f (F.insert x) : F.domain).val
    rw [_root_.map_smul,_root_.map_smul]

lemma restricted_coe (i : L) (f : SpaceTest) (x : F.core) :
    F.insert (F.restrictedAt i f x) = F.field i f (F.insert x) := rfl

lemma eq_in (x y : F.core) (h : F.insert x = F.insert y) : x = y :=
  Subtype.ext (congrArg (fun z : F.domain => (z : E)) h)

def restrictedOne (i : L) : SpaceTest →ₗ[ℂ] F.core →ₗ[ℂ] F.core where
  toFun := F.restrictedAt i
  map_add' f g := LinearMap.ext fun x => F.eq_in _ _ (by
    simp only [LinearMap.add_apply,map_add,restricted_coe])
  map_smul' c f := LinearMap.ext fun x => F.eq_in _ _ (by
    simp only [RingHom.id_apply,LinearMap.smul_apply,_root_.map_smul,restricted_coe])

def restricted : L →ₗ[ℂ] SpaceTest →ₗ[ℂ] F.core →ₗ[ℂ] F.core where
  toFun := F.restrictedOne
  map_add' i j := LinearMap.ext fun f => LinearMap.ext fun x => F.eq_in _ _ (by
    change F.insert (F.restrictedAt (i+j) f x) =
      F.insert (F.restrictedAt i f x + F.restrictedAt j f x)
    simp only [restricted_coe,map_add,LinearMap.add_apply])
  map_smul' c i := LinearMap.ext fun f => LinearMap.ext fun x => F.eq_in _ _ (by
    change F.insert (F.restrictedAt (c • i) f x) = F.insert (c • F.restrictedAt i f x)
    simp only [restricted_coe,_root_.map_smul,LinearMap.smul_apply])

lemma restrict_eq (i : L) (f : SpaceTest) (v : F.core) :
    F.insert (F.restricted i f v) = F.field i f (F.insert v) := rfl

lemma poly_restricted (l : List (L × SpaceTest)) :
    F.insert (word F.restricted ⟨d.o.Ω,F.omega_core⟩ l) = F.polynomial l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | mk i f =>
      rw [word,F.restrict_eq,ih]
      rfl

lemma core_span :
    F.core = Submodule.span ℂ
      (range fun l => (word F.restricted ⟨d.o.Ω,F.omega_core⟩ l : E)) := by
  have h (l) : (word F.restricted ⟨d.o.Ω,F.omega_core⟩ l : E) = (F.polynomial l : E) :=
    congrArg Subtype.val (F.poly_restricted l)
  simp_rw [h]
  rfl

def transformed (g : d.M.G) (l : List (L × SpaceTest)) :=
  l.map (fun a => (F.onLabels g a.1,F.onTests g a.2))

lemma transform_poly (g : d.M.G) (l : List (L × SpaceTest)) :
    d.M.onStates g (F.polynomial l : E) = (F.polynomial (F.transformed g l) : E) := by
  induction l with
  | nil => exact F.fixes g
  | cons a l ih =>
    cases a with
    | mk i f =>
      have hv : (⟨d.M.onStates g (F.polynomial l : E),
          F.invariant g (F.polynomial l).2⟩ : F.domain) = F.polynomial (F.transformed g l) :=
        Subtype.ext ih
      change d.M.onStates g (F.field i f (F.polynomial l) : E) = _
      rw [F.covariance,hv]
      rfl

lemma core_invariant (g : d.M.G) : MapsTo (d.M.onStates g) (F.core : Set E) F.core := by
  intro x hx
  apply TensorWightman.span_induction (p := fun y => d.M.onStates g y ∈ F.core) hx
  · rintro _ ⟨l,rfl⟩
    rw [F.transform_poly]
    exact F.in_core _
  · simp
  · intro a b ha hb
    rw [map_add]
    exact F.core.add_mem ha hb
  · intro c a ha
    rw [_root_.map_smul]
    exact F.core.smul_mem c ha

end FieldsOn
end TensorWightman.QFT.Wightman
end
end

section
/-! Scalar vacuum continuity in a single Schwartz slot implies Hilbert norm continuity on the cyclic domain. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Wightman.FieldsOn
open Profile
open Corr (SpaceTest)
open Flux (Ix)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E}
variable (F : FieldsOn d L)

def adjointList (l : List (L × SpaceTest)) :=
  l.reverse.map (fun a => (F.adjointLabel a.1,Corr.adj a.2))

lemma move_left (l r : List (L × SpaceTest)) :
    ⟪(F.polynomial l : E),(F.polynomial r : E)⟫_ℂ =
    ⟪d.o.Ω,(F.polynomial (F.adjointList l ++ r) : E)⟫_ℂ := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | mk i f =>
      change ⟪(F.field i f (F.polynomial l) : E),_⟫_ℂ = _
      rw [F.adjoint]
      have hp := ih ((F.adjointLabel i,Corr.adj f) :: r)
      simp only [adjointList,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
        List.append_assoc,List.cons_append,List.nil_append] at hp ⊢
      exact hp

lemma two_poly (i : L) (l r : List (L × SpaceTest)) :
    Continuous (fun f => ⟪(F.cyclicWord l : E),(F.restricted i f (F.cyclicWord r) : E)⟫_ℂ) := by
  change Continuous (fun f => ⟪(F.polynomial l : E),(F.polynomial ((i,f) :: r) : E)⟫_ℂ)
  simp_rw [F.move_left]
  exact F.tempered (F.adjointList l) r i

lemma one_poly (i : L) (l : List (L × SpaceTest)) (v : F.core) :
    Continuous (fun f => ⟪(F.cyclicWord l : E),(F.restricted i f v : E)⟫_ℂ) := by
  refine F.induction_core (fun x => Continuous
    (fun f => ⟪(F.cyclicWord l : E),(F.restricted i f x : E)⟫_ℂ)) (F.two_poly i l) ?_ ?_ ?_ v
  · simp
    exact continuous_const
  · intro x y hx hy
    simp only [map_add,Submodule.coe_add,inner_add_right]
    exact hx.add hy
  · intro c x hx
    simp only [_root_.map_smul,Submodule.coe_smul_of_tower,inner_smul_right]
    exact continuous_const.mul hx

lemma weak (i : L) (v w : F.core) :
    Continuous (fun f => ⟪(w : E),(F.restricted i f v : E)⟫_ℂ) := by
  refine F.induction_core (fun x => Continuous
    (fun f => ⟪(x : E),(F.restricted i f v : E)⟫_ℂ)) (fun l => F.one_poly i l v) ?_ ?_ ?_ w
  · simp
    exact continuous_const
  · intro x y hx hy
    simp only [Submodule.coe_add,inner_add_left]
    exact hx.add hy
  · intro c x hx
    simp only [Submodule.coe_smul_of_tower,inner_smul_left]
    exact continuous_const.mul hx

def atField (i : L) (v : F.core) : SpaceTest →ₗ[ℂ] E :=
  F.core.subtype.comp ((F.restricted i).flip v)

theorem strong (i : L) (v : F.core) :
    Continuous (fun f => (F.restricted i f v : E)) :=
  Products.strong (D := F.core) F.cyclic (F.atField i v) (F.weak i v)

def truncateTest (f : SpaceTest) (R : ℝ) := f - Carriers.tail f R

lemma truncate_support (f : SpaceTest) (R : ℝ) :
    tsupport (truncateTest f R) ⊆ tsupport f := by
  apply closure_mono
  intro x hx
  change truncateTest f R x ≠ 0 at hx
  intro h
  apply hx
  change f x - Residual.cutoff {x : H4 | R ≤ ‖x‖} zero_lt_one x • f x = 0
  change f x = 0 at h
  rw [h,smul_zero,sub_zero]

lemma truncate_limit (f : SpaceTest) : Tendsto (truncateTest f) atTop (𝓝 f) := by
  simpa only [sub_zero] using!
    (tendsto_const_nhds (x := f)).sub (Carriers.tail_small f)

lemma core_adjoint (i : L) (f : SpaceTest) (u v : F.core) :
    ⟪(F.restricted i f u : E),(v : E)⟫_ℂ =
      ⟪(u : E),(F.restricted (F.adjointLabel i) (Corr.adj f) v : E)⟫_ℂ :=
  F.adjoint i f (F.insert u) (F.insert v)

lemma product_limit (i j : L) (f g : SpaceTest) (u v : F.core) :
    Tendsto (fun R => ⟪(F.restricted i (truncateTest f R)
      (F.restricted j (truncateTest g R) u) : E),(v : E)⟫_ℂ)
      atTop (𝓝 ⟪(F.restricted i f (F.restricted j g u) : E),(v : E)⟫_ℂ) := by
  simp_rw [F.core_adjoint i]
  exact (((F.strong j u).tendsto g).comp (truncate_limit g)).inner
    (((F.strong (F.adjointLabel i) v).tendsto (Corr.adj f)).comp
      ((System.adj_continuous.tendsto f).comp (truncate_limit f)))

theorem separated (i j : L) (f g : SpaceTest) (h : Separate f g) (u : F.core) :
    F.restricted i f (F.restricted j g u) = F.restricted j g (F.restricted i f u) := by
  apply Subtype.ext
  apply Products.ext (D := F.core) F.cyclic
  intro v
  conv_lhs => rw [← inner_conj_symm]
  conv_rhs => rw [← inner_conj_symm]
  apply congrArg (starRingEnd ℂ)
  apply tendsto_nhds_unique (F.product_limit i j f g u v)
  apply (F.product_limit j i g f u v).congr'
  filter_upwards with R
  have hs : Separate (truncateTest f R) (truncateTest g R) := fun x hx y hy =>
    h x (truncate_support f R hx) y (truncate_support g R hy)
  have he := (F.locality i j _ _ (Carriers.compact f R) (Carriers.compact g R) hs (F.insert u)).symm
  exact congrArg (fun z : F.domain => ⟪(z : E),(v : E)⟫_ℂ) he

/-- Restriction retains the original Hilbert space, representation,
joint projection-valued measure, vacuum and all smeared words. -/
def system : System d L where
  domain := F.core
  vacuum := F.omega_core
  field := F.restricted
  adjointLabel := F.adjointLabel
  dense := F.cyclic
  cyclic := F.core_span
  tempered := F.strong
  adjoint := F.core_adjoint
  onLabels := F.onLabels
  onTests := F.onTests
  pullback := F.pullback
  invariant := F.core_invariant
  fixes := F.fixes
  covariance := fun g i f v => F.covariance g i f (F.insert v)
  locality := F.separated

theorem same_words (l : List (L × SpaceTest)) :
    (word F.system.field F.system.Ω l : E) = (F.polynomial l : E) :=
  congrArg (fun z : F.domain => (z : E)) (F.poly_restricted l)

lemma same_vector (i : L) (f : SpaceTest) :
    F.system.vec i f = (F.field i f ⟨d.o.Ω,F.vacuum⟩ : E) := rfl

end TensorWightman.QFT.Wightman.FieldsOn
end
end
