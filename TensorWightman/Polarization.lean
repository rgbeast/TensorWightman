module

public import TensorWightman.Support

@[expose] public section

/-! Polarized components, complex boosts and total momentum. -/
section
/-! Simultaneous boost covariance of the Fourier distributions of
finite words, including the change to successive lower momenta. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Wightman.System
open Corr (SpaceTest fromMom forward)
open Profile Tube
open Modulation (Test)
open SchwartzIntegral (sn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : System d L} {n : ℕ}

open Corr (reframe reframe_apply)
def boostG (d : Last.Data E) (a : Axis) (r : ℝ) :=
  d.M.action.pureBoost (-a.param r)
def transform (W : System d L) (a : Axis) (r : ℝ) (i : Fin n → L) :=
  W.onLabels (boostG d a r) ∘ i

lemma boost_test (W : System d L) (a : Axis) (r : ℝ) (f : Test) :
    W.onTests (boostG d a r) (smear (reframe a r f)) = smear f := by
  let h := W.onTests (boostG d a r) (smear (reframe a r f))
  have hx (x : H4) : original h (Corr.eventB (-a.param r) x) = fromMom (reframe a r f) x := by
    rw [original_apply,← boost_image d]
    exact (W.tests (boostG d a r) (smear _) _).trans (by
      rw [smear,ContinuousLinearMap.comp_apply,adapt_apply,Wightman.ordered.apply_symm_apply])
  have he : forward (original h) = f := by
    apply SchwartzMap.ext
    intro p
    rw [Corr.transform_boost _ hx,Corr.left,reframe_apply,neg_neg,inverse]
  change h = adapt (fromMom f)
  rw [← he,Corr.right,adapt_original]

lemma boost_letters (W : System d L) (a : Axis) (r : ℝ) (i : Fin n → L) (f : Fin n → Test) :
    d.M.onStates (boostG d a r) (W.letters i (smear ∘ (reframe a r ∘ f)) : E) =
      (W.letters (W.transform a r i) (smear ∘ f) : E) := by
  let g := boostG d a r
  induction n with
  | zero =>
    simp only [letters,List.ofFn_zero,word]
    exact W.fixes g
  | succ n ih =>
    let v := W.letters (Fin.tail i) (smear ∘ (reframe a r ∘ Fin.tail f))
    have hv : (⟨d.M.onStates g v,W.invariant g v.2⟩ : W.domain) =
        W.letters (W.transform a r (Fin.tail i)) (smear ∘ Fin.tail f) :=
      Subtype.ext (ih _ _)
    rw [W.cons,W.cons]
    change d.M.onStates g (W.field (i 0) (smear (reframe a r (f 0))) v : E) = _
    erw [W.covariance g (i 0) _ v,hv]
    dsimp only [g]
    rw [W.boost_test]
    rfl

lemma sums_boost (b : Space3) (p : Points n) :
    Lists.sums (B b ∘ p) = B b ∘ Lists.sums p := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [comp_apply,Lists.sums_zero,map_sum]
    · rw [comp_apply,Lists.sums_succ,Lists.sums_succ]
      exact congrFun (ih (Fin.tail p)) j

def step (n : ℕ) (a : Axis) (r : ℝ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (F := ℂ) (a.lift n r)

lemma step_gaps (a : Axis) (r : ℝ) (p : Points n) :
    a.lift n r (lower n (Lists.gaps n p)) =
      lower n (Lists.gaps n (B (-a.param r) ∘ p)) := by
  change a.lift n r (lower n (Lists.sums p)) = lower n (Lists.sums (B (-a.param r) ∘ p))
  rw [sums_boost]
  funext j
  exact congrFun (Corr.down_lift a r (Lists.sums p j)) 0

lemma step_elementary (a : Axis) (r : ℝ) (f : Fin n → Test) :
    step n a r (flip n (Lists.elementary f)) =
    flip n (Lists.elementary (reframe a r ∘ f)) := by
  apply SchwartzMap.ext
  intro y
  obtain ⟨z,rfl⟩ := (lower n).surjective y
  obtain ⟨p,rfl⟩ := (Lists.gaps n).surjective z
  change Lists.simple f ((Lists.gaps n).symm (lower n (a.lift n r (lower n (Lists.gaps n p))))) =
    Lists.simple (reframe a r ∘ f) ((Lists.gaps n).symm (lower n (lower n (Lists.gaps n p))))
  have he (x : Points n) : lower n (lower n x) = x := (lower n).symm_apply_apply x
  rw [step_gaps,he,he,ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]
  simp only [Lists.simple_eval,comp_apply,reframe_apply,B_apply]

theorem ext_tests {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A C : RawTest n →L[ℂ] F}
    (h : ∀ f : Fin n → Test, A (flip n (Lists.elementary f)) =
        C (flip n (Lists.elementary f))) : A = C := by
  have he : A.comp (flip n) = C.comp (flip n) := by
    apply ContinuousLinearMap.ext_on (Lists.elem_dense n)
    rintro _ ⟨f,rfl⟩
    exact h _
  ext G
  rw [← flip_flip G]
  exact congrArg (fun H : RawTest n →L[ℂ] F => H (flip n G)) he

theorem boost_distribution (W : System d L) (a : Axis) (r : ℝ) (i : Fin n → L) (F : RawTest n) :
    d.M.onStates (boostG d a r) (W.distribution i (pull (a.lift n r) F)) =
      W.distribution (W.transform a r i) F := by
  have he : (d.M.onStates (boostG d a r)).comp ((W.distribution i).comp (step n a r)) =
      W.distribution (W.transform a r i) := by
    apply ext_tests
    intro f
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,step_elementary,
      W.on_products,W.on_products,W.boost_letters]
  exact congrArg (fun H : RawTest n →L[ℂ] E => H F) he

def scalar (W : System d L) (i : Fin n → L) := Cone.scalar (W.distribution i) d.o.Ω

theorem boost_vacuum (W : System d L) (a : Axis) (r : ℝ) (i : Fin n → L) (F : RawTest n) :
    W.scalar i (pull (a.lift n r) F) = W.scalar (W.transform a r i) F := by
  have he := d.M.action.inner (boostG d a r) d.o.Ω
    (W.distribution i (pull (a.lift n r) F))
  change ⟪d.M.onStates _ d.o.Ω,d.M.onStates _ _⟫_ℂ = _ at he
  erw [W.fixes (boostG d a r),W.boost_distribution] at he
  exact he.symm

end TensorWightman.QFT.Wightman.System
end
end

section
/-! Multilinearity of an ordered distribution as a function of the
component labels. No topology on the label space is needed. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Wightman.System
open Corr (SpaceTest fromMom forward)
open Profile Tube
open Modulation (Test)
open SchwartzIntegral (sn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : System d L} {n : ℕ}

lemma linear_slot (W : System d L) (i : Fin n → L) (f : Fin n → SpaceTest) (k : Fin n) :
    ∃ T : L →ₗ[ℂ] W.domain, ∀ u, T u = W.letters (update i k u) f := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) k
    · refine ⟨{ toFun := fun u => W.field u (f 0) (W.letters (Fin.tail i) (Fin.tail f))
                map_add' := by intro v w; simp
                map_smul' := by intro c v; simp },fun u => ?_⟩
      rw [W.cons,update_self,Fin.tail_update_zero]
      rfl
    · obtain ⟨T,hT⟩ := ih (Fin.tail i) (Fin.tail f) j
      refine ⟨(W.field (i 0) (f 0)).comp T,fun u => ?_⟩
      rw [LinearMap.comp_apply,hT,W.cons,update_of_ne (Fin.succ_ne_zero j).symm,Fin.tail_update_succ]

def multi (W : System d L) (n : ℕ) :
    MultilinearMap ℂ (fun _ : Fin n => L) (Cone.Distribution E n) where
  toFun i := W.distribution i
  map_update_add' := @fun dec i k x y => by
    rw [Subsingleton.elim dec (by clear dec; infer_instance)]
    clear dec
    apply ext_tests
    intro f
    obtain ⟨T,hT⟩ := W.linear_slot i (smear ∘ f) k
    rw [add_apply,W.on_products,W.on_products,W.on_products,← hT,← hT,← hT,
      map_add,Submodule.coe_add]
  map_update_smul' := @fun dec i k c x => by
    rw [Subsingleton.elim dec (by clear dec; infer_instance)]
    clear dec
    apply ext_tests
    intro f
    obtain ⟨T,hT⟩ := W.linear_slot i (smear ∘ f) k
    rw [smul_apply,W.on_products,W.on_products,← hT,← hT,
      _root_.map_smul,Submodule.coe_smul_of_tower]

theorem expanded (W : System d L) {I : Fin n → Type} [∀ k, Fintype (I k)]
    (v : ∀ k, I k → L) (c : ∀ k, I k → ℂ) (F : RawTest n) :
    W.scalar (fun k => ∑ u, c k u • v k u) F =
      ∑ a : ∀ k, I k, (∏ k, c k (a k)) * W.scalar (fun k => v k (a k)) F := by
  have he := (W.multi n).map_sum (α := I) (fun k u => c k u • v k u)
  change ⟪d.o.Ω,W.multi n (fun k => ∑ u, c k u • v k u) F⟫_ℂ = _
  rw [he,sum_apply,inner_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MultilinearMap.map_smul_univ _ (fun k => c k (a k)) (fun k => v k (a k)),
    smul_apply,inner_smul_right]
  rfl

theorem changes (W : System d L) {I : Fin n → Type} [∀ k, Fintype (I k)]
    (v : ∀ k, I k → L) (c : ℂ → ∀ k, I k → ℂ)
    (h : ∀ k u, Differentiable ℂ (fun z => c z k u)) (F : RawTest n) :
    Differentiable ℂ (fun z => W.scalar (fun k => ∑ u, c z k u • v k u) F) := by
  simp_rw [W.expanded v]
  apply Differentiable.fun_sum
  intro a _
  exact (Differentiable.fun_finsetProd (u := Finset.univ) (f := fun k z => c z k (a k))
    (fun k _ => h k _)).mul (differentiable_const _)

end TensorWightman.QFT.Wightman.System

namespace TensorWightman.QFT.Wightman
open Profile Tube
open Fields (Args Index weight act realBoost wick turn basis)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ}

def contract (C : Index r → L) (u : Args r) : L :=
  ∑ k, Fields.weight u k • C ⟨u.1,k⟩

lemma contract_basis (C : Index r → L) (j : Index r) : contract C (basis j) = C j := by
  change (∑ b : Fin (r j.1) → Fin 4, Fields.weight (basis j) b • C ⟨j.1,b⟩) = _
  rw [Finset.sum_eq_single j.2]
  · erw [Fields.basis_weight j j.2,ite_eq_left rfl,one_smul]
  · intro b _ hb
    erw [Fields.basis_weight j b,ite_eq_right (Ne.symm hb),zero_smul]
  · simp

/-- The boost law is needed only for the ordinary components,
only at real boosts. No analytic hypotheses on the label space. -/
structure Multiplet (W : System d L) {Tag : Type} (r : Tag → ℕ) where
  C : Index r → L
  hermitian : ∀ i, W.adjointLabel (C i) = C i
  fixed : ∀ x i, W.onLabels (d.M.pureTranslation x) (C i) = C i
  real : ∀ a t i, W.onLabels (System.boostG d a t) (C i) =
      contract C (realBoost a t (basis i))

namespace Multiplet
variable (M : Multiplet W r)

theorem boost_contract (a : Axis) (t : ℝ) (u : Args r) :
    W.onLabels (System.boostG d a t) (contract M.C u) = contract M.C (realBoost a t u) := by
  rw [contract,map_sum]
  simp only [_root_.map_smul,M.real,contract,Finset.smul_sum,smul_smul]
  change (∑ x : Fin (r u.1) → Fin 4, ∑ b : Fin (r u.1) → Fin 4, (Fields.weight u x *
    Fields.weight (realBoost a t (basis (r := r) ⟨u.1,x⟩)) b) • M.C ⟨u.1,b⟩) =
    ∑ b : Fin (r u.1) → Fin 4, Fields.weight (realBoost a t u) b • M.C ⟨u.1,b⟩
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  have hh := Fields.expand_weight (Fields.expand_lor a t) u b
  change Fields.weight (realBoost a t u) b = ∑ x : Fin (r u.1) → Fin 4,
    Fields.weight u x * Fields.weight (realBoost a t (basis (r := r) ⟨u.1,x⟩)) b at hh
  rw [hh,Finset.sum_smul]

theorem complex_curve (a : Axis) (u : Fin n → Args r) (F : RawTest n) :
    Differentiable ℂ (fun z => W.scalar (fun k => contract M.C (Fields.boost a z (u k))) F) :=
  W.changes (I := fun k => Fin (r (u k).1) → Fin 4)
    (fun k b => M.C ⟨(u k).1,b⟩)
    (fun z k b => Fields.weight (Fields.boost a z (u k)) b)
    (fun k b => Fields.weight_diff a (u k) b) F

end Multiplet
end TensorWightman.QFT.Wightman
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

namespace Multiplet
variable (M : Multiplet W r)
def label (u : Args r) := contract M.C (wick u)
def amplitude (u : Fin n → Args r) := W.scalar (M.label ∘ u)
def reading (u : Fin n → Args r) := value (M.amplitude u)

lemma adj_contract (u : Args r) :
    W.adjointLabel (contract M.C u) = contract M.C (Fields.adj u) := by
  simp only [contract,map_sum,map_smulₛₗ,M.hermitian]
  change (∑ k : Fin (r u.1) → Fin 4, conj (Fields.weight u k) • M.C ⟨u.1,k⟩) =
    ∑ k : Fin (r u.1) → Fin 4, Fields.weight (Fields.adj u) k • M.C ⟨u.1,k⟩
  simp [Fields.weight,Fields.adj,Fields.act,Pol.adj,map_prod]
  rfl

theorem adj_label (u : Args r) :
    W.adjointLabel (M.label u) = M.label (Fields.T (Fields.adj u)) := by
  rw [label,adj_contract,(Fields.reflected alongX u).1]
  rfl

lemma real_labels (a : Axis) (t : ℝ) (u : Fin n → Args r) :
    W.transform a t (M.label ∘ u) =
      fun k => contract M.C (Fields.boost a t (wick (u k))) := by
  funext k
  simp only [System.transform,comp_apply,label,Fields.boost_real,M.boost_contract]

theorem rotate (hw : W.Fixed) (a : Axis) (u : Fin n → Args r)
    {y : Points n} {θ : ℝ} (hy : y ∈ positive n) (hθ : |θ| < π)
    (hr : a.rotate y θ ∈ positive n) :
    M.reading u (a.rotate y θ) = M.reading (turn a θ ∘ u) y := by
  have hb (t : ℝ) :
      M.amplitude u (pull (a.lift n t) (euclideanTest y)) =
        W.scalar (fun k => contract M.C (Fields.boost a t (wick (u k)))) (euclideanTest y) := by
    rw [amplitude,W.boost_vacuum,M.real_labels]
  have hs : Carriers.OnCompact (causal n) (M.amplitude u) := System.support hw _ _
  have hh := a.rotate_value hs hy hθ hr
    (M.complex_curve a (wick ∘ u) (euclideanTest y)) hb
  simp only [comp_apply,Fields.wick_turn] at hh
  exact hh

theorem quarter (hw : W.Fixed) (a : Axis) (u : Fin n → Args r)
    {y : Points n} (hy : y ∈ positive n) (hx : ∀ j, 0 < Pairing.dot a.e (y j).2) :
    M.reading u (a.rotate y (π/2)) = M.reading (turn a (π/2) ∘ u) y := by
  refine M.rotate hw a u hy ?_ ?_
  · rw [abs_of_pos (by positivity)]
    linarith [Real.pi_pos]
  · intro k
    simpa only [a.rotate_time,Real.cos_pi_div_two,Real.sin_pi_div_two,zero_mul,one_mul,
      zero_add] using hx k

theorem analytic (u : Fin n → Args r) : AnalyticOnNhd ℝ (M.reading u) (positive n) :=
  Pair.ordered_analytic (M.amplitude u)

def multiplier (k : Fin 4) : ℂ := if k = 0 then Complex.I else 1
def phase (i : Index r) : ℂ := ∏ k, multiplier (i.2 k)

lemma multiplier_apply (v : Pol.Vec) (i : Fin 4) :
    Pol.wick v i = multiplier i * v i := by
  fin_cases i <;> simp [multiplier,Pol.wick,Pol.E0]
  ring

lemma wick_weight (u : Args r) (b : Fin (r u.1) → Fin 4) :
    Fields.weight (wick u) b = phase (r := r) ⟨u.1,b⟩ * Fields.weight u b := by
  change (∏ k, Pol.wick (u.2 k) (b k)) = _
  simp only [multiplier_apply,Finset.prod_mul_distrib]
  rfl

lemma phase_ne (i : Index r) : phase i ≠ 0 := by
  unfold phase
  apply Finset.prod_ne_zero_iff.mpr
  intro k _
  unfold multiplier
  split <;> simp

lemma label_basis (i : Index r) : M.label (basis i) = phase i • M.C i := by
  rw [label,contract]
  change (∑ k : Fin (r i.1) → Fin 4, Fields.weight (wick (basis i)) k • M.C ⟨i.1,k⟩) = _
  rw [Finset.sum_eq_single i.2]
  · erw [wick_weight (basis i) i.2,Fields.basis_weight i i.2,ite_eq_left rfl,mul_one]
    rfl
  · intro b _ hb
    erw [wick_weight (basis i) b,Fields.basis_weight i b,ite_eq_right (Ne.symm hb),mul_zero,zero_smul]
  · simp

def generators (hs : Submodule.span ℂ (Set.range M.C) = ⊤) : W.Generators where
  J := Index r
  label := M.label ∘ basis
  span := by
    apply top_unique
    rw [← hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have h := Submodule.subset_span (R := ℂ) (mem_range_self (f := M.label ∘ basis) i)
    have ht := Submodule.smul_mem _ (phase i)⁻¹ h
    rw [comp_apply,label_basis,inv_smul_smul₀ (phase_ne i)] at ht
    exact ht
  translation := by
    intro x i
    rw [comp_apply,label_basis,_root_.map_smul,M.fixed]

end Multiplet

end TensorWightman.QFT.Wightman
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Wightman.System
open Corr (SpaceTest fromMom forward)
open Profile Tube
open Modulation (Test)
open SchwartzIntegral (sn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : System d L} {n : ℕ}

open Modulation (shift Pure)
open Tests (tensor)
open Residual (Form)

lemma all_dual (q : Four) : ∃ a : H4, dual a = q := by
  let x := (2 * π)⁻¹ • q
  refine ⟨coords (x.1,-x.2),?_⟩
  change (2*π) • (x.1,-(-x.2.1),-(-x.2.2.1),-(-x.2.2.2)) = q
  simp only [neg_neg]
  exact smul_inv_smul₀ (show 2*π ≠ 0 by positivity) q

lemma temperate (k : Fin n) (a : H4) :
    Function.HasTemperateGrowth (fun p => Complex.exp (key k a p)) := by
  refine ⟨(key k a).contDiff.cexp,fun j => ⟨0,‖key k a‖^j,fun p => ?_⟩⟩
  exact (Residual.exp_jet _ _ _).trans (by
    rw [Modulation.norm_exp (pure_key k),pow_zero,one_mul,mul_one])

def modulate (k : Fin n) (a : H4) : RawTest n →L[ℂ] RawTest n := by
  let T := SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ) (temperate k a)
  exact {
    toFun := T
    map_add' := map_add T
    map_smul' := by
      intro c f
      apply SchwartzMap.ext
      intro p
      change c * f p * Complex.exp _ = c * (f p * Complex.exp _)
      exact mul_assoc _ _ _
    cont := T.continuous }

lemma mod_apply (k : Fin n) (a : H4) (F : RawTest n) (p : Points n) :
    modulate k a F p = character (dual a) (p k) * F p := by
  rw [← shift_apply]
  exact mul_comm (F p) (Complex.exp (key k a p))

lemma mod_element (a : H4) (f : Fin (n+1) → Test) :
    modulate (0 : Fin (n+1)) a (Lists.elementary f) =
      Lists.elementary (Modulation.translate a ∘ f) := by
  apply SchwartzMap.ext
  intro p
  obtain ⟨q,rfl⟩ := (Lists.gaps (n+1)).surjective p
  have he (u : Fin (n+1) → Test) : Lists.elementary u (Lists.gaps (n+1) q) = Lists.simple u q :=
    congrArg (Lists.simple u) ((Lists.gaps (n+1)).symm_apply_apply q)
  rw [mod_apply,he,he,shifted]
  exact congrArg (fun z => character (dual a) z * Lists.simple f q) (Lists.sums_zero q)

lemma translated_element (hw : W.Fixed) (i : Fin (n+1) → L) (a : H4) (f : Fin (n+1) → Test) :
    W.momentum i (modulate (0 : Fin (n+1)) a (Lists.elementary f)) =
      d.spectral.A.T (dual a) (W.momentum i (Lists.elementary f)) := by
  have h := congrArg (W.momentum i) (mod_element a f)
  have h' := congrArg (d.spectral.A.T (dual a)) (W.on_elements i f)
  exact h.trans ((W.on_elements i (Modulation.translate a ∘ f)).trans
    ((translate_letters hw a i f).trans h'.symm))

omit [CompleteSpace E] in
lemma lift_elements {D : Cone.Distribution E (n+1)} {a : H4} {R : E →L[ℂ] E}
    (h : ∀ f, D (modulate (0 : Fin (n+1)) a (Lists.elementary f)) = R (D (Lists.elementary f)))
    (F : RawTest (n+1)) : D (modulate 0 a F) = R (D F) := by
  have he : D.comp (modulate (0 : Fin (n+1)) a) = R.comp D := by
    apply ContinuousLinearMap.ext_on (Lists.elem_dense (n+1))
    rintro _ ⟨f,rfl⟩
    exact h f
  exact congrArg (fun T : RawTest (n+1) →L[ℂ] E => T F) he

theorem block_translation (hw : W.Fixed) (i : Fin (n+1) → L) (a : H4)
    (F : RawTest (n+1)) :
    W.momentum i (modulate 0 a F) = d.spectral.A.T (dual a) (W.momentum i F) :=
  lift_elements (a := a) (D := W.momentum i) (R := d.spectral.A.T (dual a))
    (translated_element hw i a) F

def leading (W : System d L) (i : Fin (n+1) → L) (G : RawTest n) : Test →L[ℂ] E :=
  ((W.momentum i).comp (Lists.pack n)).comp (Tests.tensorLeft G)

theorem leading_law (hw : W.Fixed) (i : Fin (n+1) → L) (G : RawTest n) :
    Intertwines d.spectral.A (W.leading i G) := by
  intro q f g hg
  obtain ⟨a,rfl⟩ := all_dual q
  have he : Lists.pack n (tensor g G) = modulate 0 a (Lists.pack n (tensor f G)) := by
    apply SchwartzMap.ext
    intro p
    change g (p 0) * G (Fin.tail p) =
      modulate (0 : Fin (n+1)) a (Lists.pack n (tensor f G)) p
    rw [hg,mod_apply,mul_assoc]
    rfl
  exact (congrArg (W.momentum i) he).trans
    (block_translation hw i a (Lists.pack n (tensor f G)))

end TensorWightman.QFT.Wightman.System
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Wightman.System
open Corr (SpaceTest fromMom forward)
open Profile Tube
open Modulation (Test)
open SchwartzIntegral (sn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : System d L} {n : ℕ}

open Corr (oneTest down onMom)
open Tests (tensor)

lemma scalar_split (y p : Points (n+1)) :
    Cone.exponent (n+1) y p = Cone.exponent 1 (Pair.single (y 0)) (Pair.single (p 0)) +
    Cone.exponent n (Fin.tail y) (Fin.tail p) := by
  apply Complex.ext
  · simp [Cone.exponent_re,Cone.temporal,Pair.single,Fin.sum_univ_succ,Fin.tail]
    ring
  · simp [Cone.exponent_im,Cone.positional,Pair.single,Fin.sum_univ_succ,Fin.tail]

def joined (y : Points (n+1)) : RawTest (n+1) :=
  Lists.pack n (tensor (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ Tensor.only.symm
    (oneTest (y 0))) (euclideanTest (Fin.tail y)))

lemma factor_germ {y : Points (n+1)} (hy : y ∈ positive (n+1))
    (p : Points (n+1)) (hp : p ∈ causal (n+1)) :
    ⇑(euclideanTest y) =ᶠ[𝓝 p] ⇑(joined y) := by
  have hh : Continuous (fun u : Points (n+1) => Pair.single (u 0)) :=
    continuous_pi fun _ => continuous_apply 0
  have ht : Continuous (fun u : Points (n+1) => (Fin.tail u : Points n)) :=
    continuous_pi fun j => continuous_apply j.succ
  filter_upwards [Residual.packet_near (Cone.damping hy) (causal_sub _ hp),
      (Residual.packet_near (Cone.damping (y := Pair.single (y 0)) (fun _ => hy 0))
        (causal_sub 1 (show Pair.single (p 0) ∈ causal 1 from fun _ => hp 0))).comp_tendsto
          (hh.tendsto p),
      (Residual.packet_near (Cone.damping (y := Fin.tail y) (fun j => hy j.succ))
        (causal_sub n (show Fin.tail p ∈ causal n from fun j => hp j.succ))).comp_tendsto
          (ht.tendsto p)] with q h a b
  change euclideanTest y q =
    oneTest (y 0) (Pair.single (q 0)) * euclideanTest (Fin.tail y) (Fin.tail q)
  exact h.trans (by rw [scalar_split,Complex.exp_add]; exact congrArg₂ (· * ·) a.symm b.symm)

theorem factor (hw : W.Fixed) (i : Fin (n+1) → L)
    {y : Points (n+1)} (hy : y ∈ positive (n+1)) :
    W.point i y = W.leading i (flip n (euclideanTest (Fin.tail y))) (onMom (oneTest (y 0))) := by
  have he : flip (n+1) (joined y) =
      Lists.pack n (tensor (onMom (oneTest (y 0))) (flip n (euclideanTest (Fin.tail y)))) := by
    apply SchwartzMap.ext
    intro p
    rfl
  refine Eq.trans (b := W.distribution i (joined y)) ?_ (congrArg (W.momentum i) he)
  exact ext_inner_left ℂ fun v => germ_eq (support hw i v) (causal_closed _) (factor_germ hy)

end TensorWightman.QFT.Wightman.System
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Wightman.System
open Corr (SpaceTest fromMom forward)
open Profile Tube
open Modulation (Test)
open SchwartzIntegral (sn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : System d L} {n : ℕ}

open Corr (oneTest down onMom)

def prepend (x : Four) (y : Points n) : Points (n+1) := Fin.cons x y
lemma positive_prepend {x : Four} {y : Points n} (hx : 0 < x.1) (hy : y ∈ positive n) :
    prepend x y ∈ positive (n+1) := by
  intro k
  cases k using Fin.cases with
  | zero => exact hx
  | succ j => exact hy j

end TensorWightman.QFT.Wightman.System
end
end

section
/-! The vacuum expectation only sees the zero total momentum slice.
An exact equality on that slice suffices, without any information
about transverse derivatives in the total momentum. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Wightman.System
open Corr (SpaceTest fromMom forward)
open Profile Tube
open Modulation (Test)
open SchwartzIntegral (sn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : System d L} {n : ℕ}

open Tests (tensor)
open Lists (pack peel)

lemma vacuum_zero (s : Spectral E) :
    let F := Null.F s
    ∀ᵐ x ∂F.measure, F.momentum x ≠ 0 → F.ψ s.o.Ω x = 0 := by
  let F := Null.F s
  have he : s.P.μ s.o.Ω {0}ᶜ = 0 := by
    apply (constant_iff_atom _).mp
    intro q
    rw [s.coefficients,s.coefficients,s.invariant,s.invariant]
  have hm := (measurableSet_singleton (0 : Four)).compl
  have h : s.P.P {0}ᶜ s.o.Ω = 0 := by
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [PVM.Family.scalar_projection s.P hm,he]
    rfl
  filter_upwards [F.projection hm s.o.Ω,F.psi_zero] with x hx h0 hx'
  change F.ψ (s.P.P {0}ᶜ s.o.Ω) x = (F.momentum ⁻¹' {0}ᶜ).indicator (F.ψ s.o.Ω) x at hx
  rw [h,h0,indicator_of_mem (show x ∈ F.momentum ⁻¹' {0}ᶜ from hx')] at hx
  exact hx.symm

lemma vacuum_leading (hw : W.Fixed) (i : Fin (n+1) → L) (G : RawTest n)
    (f g : Test) (he : f 0 = g 0) :
    ⟪d.o.Ω,W.leading i G f⟫_ℂ = ⟪d.o.Ω,W.leading i G g⟫_ℂ := by
  let F := Null.F d.spectral
  rw [F.pair,F.pair]
  apply integral_congr_ae
  have h := F.value d.spectral.coefficients d.spectral.positive (leading_law hw i G)
  filter_upwards [h f,h g,vacuum_zero d.spectral] with x hf hg hz
  rw [hf,hg]
  by_cases hp : F.momentum x = 0
  · rw [hp,he]
  · have h0 : F.ψ d.o.Ω x = 0 := hz hp
    rw [h0,inner_zero_left,inner_zero_left]

def pin (n : ℕ) : RawTest (n+1) →L[ℂ] RawTest (n+1) :=
  (pack n).comp ((Tests.tensorRight heat).comp ((Tests.atSlice 0).comp (peel n)))

lemma pin_apply (F : RawTest (n+1)) (p : Points (n+1)) :
    pin n F p = heat (p 0) * F (prepend 0 (Fin.tail p)) := rfl

lemma zero_future : future 0 := by simp [future,mink,Pairing.dot]
lemma heat_zero : heat 0 = 1 := by
  rw [heat_value (show 0 ∈ cone from zero_future)]
  simp

lemma elementary_pin (f : Fin (n+1) → Test) :
    pin n (Lists.simple f) = pack n (tensor (f 0 0 • heat) (Lists.simple (Fin.tail f))) := by
  apply SchwartzMap.ext
  intro p
  rw [pin_apply,Lists.simple]
  change heat (p 0) * (f 0 0 * (Lists.simple (Fin.tail f)) (Fin.tail p)) =
    (f 0 0 • heat) (p 0) * (Lists.simple (Fin.tail f)) (Fin.tail p)
  rw [smul_apply,smul_eq_mul]
  ring

def expected (W : System d L) (i : Fin n → L) := Cone.scalar (W.momentum i) d.o.Ω

theorem vacuum_pin (hw : W.Fixed) (i : Fin (n+1) → L) (F : RawTest (n+1)) :
    W.expected i F = W.expected i (pin n F) := by
  have h : W.expected i = (W.expected i).comp (pin n) := by
    apply Lists.ext
    intro f
    rw [ContinuousLinearMap.comp_apply,elementary_pin,Lists.simple]
    exact vacuum_leading hw i (Lists.simple (Fin.tail f)) (f 0) (f 0 0 • heat) (by
      rw [smul_apply,heat_zero,smul_eq_mul,mul_one])
  exact congrArg (fun D : RawTest (n+1) →L[ℂ] ℂ => D F) h

def reset : {k : ℕ} → Points k → Points k
  | 0, p => p
  | _+1,p => prepend 0 (Fin.tail p)

lemma reset_continuous (n : ℕ) : Continuous (@reset n) := by
  cases n with
  | zero => exact continuous_id
  | succ n =>
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero => exact continuous_const
    | succ j => exact continuous_apply j.succ

lemma reset_causal {q : Points n} (h : q ∈ causal n) : reset q ∈ causal n := by
  cases n with
  | zero => exact h
  | succ n =>
    intro i
    cases i using Fin.cases with
    | zero => exact zero_future
    | succ j => exact h j.succ

lemma zero_total (p : Points n) : ∑ j, ((Lists.gaps n).symm (reset p)) j = 0 := by
  cases n with
  | zero => exact Finset.sum_of_isEmpty _
  | succ n =>
    rw [← Lists.sums_zero]
    exact congrFun ((Lists.gaps _).apply_symm_apply (reset p)) 0

theorem slice_eq (hw : W.Fixed) (i : Fin n → L) {F G : RawTest n}
    (hg : ∀ p ∈ causal n, (fun q => F (reset q)) =ᶠ[𝓝 p] (fun q => G (reset q))) :
    W.expected i F = W.expected i G := by
  cases n with
  | zero => exact germ_eq (causal_support hw i d.o.Ω) (causal_closed 0) hg
  | succ n =>
    rw [vacuum_pin hw i F,vacuum_pin hw i G]
    apply germ_eq (causal_support hw i d.o.Ω) (causal_closed (n+1))
    intro p hp
    filter_upwards [hg p hp] with q h
    exact congrArg (heat (q 0) * ·) h

end TensorWightman.QFT.Wightman.System
end
end

section
open MeasureTheory Set Filter Topology Function Metric
open scoped Real
noncomputable section
namespace TensorWightman.QFT.ChargeBoundary
open Residual Profile Tube Tensor Modulation
variable {n : ℕ}

def localBump (k : ℕ) : ContDiffBump (0 : H4) :=
  ⟨(1 / ((k:ℝ) + 1))/2, 1 / ((k:ℝ) + 1), by positivity, half_lt_self (by positivity)⟩

def center (k : ℕ) := smoothBump (localBump k)

lemma center_small {U : Set H4} (hu : U ∈ 𝓝 0) :
    ∀ᶠ k in atTop, tsupport (center k) ⊆ U := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hu
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hr)]
    with k hk
  intro y hy
  have hv := bump_support (localBump k) hy
  rw [ContDiffBump.tsupport_normed_eq] at hv
  exact h (mem_ball.mpr ((mem_closedBall.mp hv).trans_lt hk))

lemma center_compact (k : ℕ) : HasCompactSupport ⇑(center k) :=
  HasCompactSupport.of_support_subset_isCompact
    ((localBump k).hasCompactSupport_normed (μ := volume))
    ((subset_tsupport _).trans (bump_support _))

lemma center_real (k : ℕ) (v : H4) : (center k v).im = 0 := rfl

lemma centered_limit {G : H4 → ℂ} (hg : Continuous G) :
    Tendsto (fun k => ∫ v, center k v * G v) atTop (𝓝 (G 0)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r,hr,h⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := 0)) _ (half_pos hε)
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hr)]
    with k hk
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  apply bump_error (U := univ) (x := 0) (f := fun _ => G) (s := 0)
    (localBump k) (subset_univ _) (fun _ _ _ => (hg.comp continuous_snd).continuousAt)
  intro v hv
  rw [ContDiffBump.tsupport_normed_eq] at hv
  exact h ((mem_closedBall.mp hv).trans_lt hk)

end TensorWightman.QFT.ChargeBoundary
end
end
