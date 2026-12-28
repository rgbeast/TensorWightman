module

public import TensorWightman.Polarization

@[expose] public section

/-! Cuts, adjoints and the reflected Gram pairing. -/
section
/-! Moving the innermost factor across the scalar product. A cut
represents the reversed left word followed by the right word. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Lists
open Profile Tube
variable {n m l : ℕ}

inductive Cut : ℕ → ℕ → ℕ → Type
  | start (m : ℕ) : Cut 0 m m
  | step {n m l : ℕ} : Cut n (m+1) l → Cut (n+1) m l

namespace Cut
variable {X : Type} (D : Cut n m l)

def atLength : (n m : ℕ) → Cut n m (n+m)
  | 0,m => by rw [Nat.zero_add]; exact start m
  | n+1,m => by rw [Nat.succ_add]; exact step (atLength n (m+1))

def join : {n m l : ℕ} → Cut n m l → (Fin n → X) → (Fin m → X) → (Fin l → X)
  | _,_,_,start _,_,y => y
  | _,_,_,step A,x,y => A.join (Fin.tail x) (Fin.cons (x 0) y)

def pieces : {n m l : ℕ} → Cut n m l → Points l → Points n × Points m
  | _,_,_,start _,p => (0,p)
  | _,_,_,step A,p =>
    (Fin.cons ((A.pieces p).2 0) (A.pieces p).1,Fin.tail (A.pieces p).2)

lemma pieces_join (x : Points n) (y : Points m) : D.pieces (D.join x y) = (x,y) := by
  induction D with
  | start m => exact Prod.ext (Subsingleton.elim _ _) rfl
  | step A ih =>
    rw [join,pieces,ih]
    simp

lemma join_pieces (p : Points l) : D.join (D.pieces p).1 (D.pieces p).2 = p := by
  induction D with
  | start m => rfl
  | step A ih =>
    rw [join,pieces]
    simp only [Fin.tail_cons,Fin.cons_zero,Fin.cons_self_tail]
    exact ih p

def linear : Points l ≃ₗ[ℝ] Points n × Points m where
  toFun := D.pieces
  invFun q := D.join q.1 q.2
  left_inv := D.join_pieces
  right_inv _ := D.pieces_join _ _
  map_add' p q := by
    induction D with
    | start m => exact Prod.ext (Subsingleton.elim _ _) rfl
    | step A ih =>
      rw [pieces,ih]
      refine Prod.ext ?_ rfl
      funext i
      cases i using Fin.cases <;> rfl
  map_smul' c p := by
    change D.pieces (c • p) = c • D.pieces p
    induction D with
    | start m => exact Prod.ext (Subsingleton.elim _ _) rfl
    | step A ih =>
      rw [pieces,ih]
      refine Prod.ext ?_ rfl
      funext i
      cases i using Fin.cases <;> rfl

def split := D.linear.toContinuousLinearEquiv
def block (n m : ℕ) : (Points n × Points m) ≃L[ℝ] (Points n × Points m) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x => (-x.1,x.2)
    invFun := fun x => (-x.1,x.2)
    left_inv := by intro x; simp
    right_inv := by intro x; simp
    map_add' := by intro x y; simp [add_comm]
    map_smul' := by intro r x; simp }
def pair := D.split.trans (block n m)

lemma pair_eval (p : Points l) : D.pair p = (-(D.pieces p).1,(D.pieces p).2) := rfl

lemma sum_pieces (p : Points l) :
    (∑ k, (D.pieces p).1 k) + (∑ k, (D.pieces p).2 k) = ∑ k, p k := by
  induction D with
  | start m => rw [Finset.sum_of_isEmpty,zero_add]; rfl
  | step A ih =>
    rw [← ih p,pieces,Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,Fin.tail]
    conv_rhs => rw [Fin.sum_univ_succ]
    abel

lemma zero_sum {p : Points l} (h : ∑ k, p k = 0) :
    (∑ k, (D.pair p).1 k) = ∑ k, (D.pair p).2 k := by
  rw [pair_eval]
  simp only [Pi.neg_apply,Finset.sum_neg_distrib]
  rw [← D.sum_pieces] at h
  exact neg_eq_of_add_eq_zero_right h

lemma sum_causal {p : Points n} (h : sums p ∈ causal n) : future (∑ k, p k) := by
  cases n with
  | zero => rw [Finset.sum_of_isEmpty]; exact Wightman.System.zero_future
  | succ n => rw [← sums_zero]; exact h 0

lemma tail_causal {p : Points (n+1)} (h : sums p ∈ causal (n+1)) : sums (Fin.tail p) ∈ causal n :=
  fun j => by rw [← sums_succ]; exact h j.succ

theorem carriers {p : Points l} (h : ∑ k, p k = 0) (hc : sums p ∈ causal l) :
    sums (D.pair p).1 ∈ causal n ∧ sums (D.pair p).2 ∈ causal m := by
  induction D with
  | start m => exact ⟨fun j => Fin.elim0 j,hc⟩
  | step A ih =>
    obtain ⟨hl,hr⟩ := ih h hc
    have hu : sums (A.step.pair p).2 ∈ causal _ := tail_causal hr
    refine ⟨fun j => ?_,hu⟩
    cases j using Fin.cases with
    | zero =>
      rw [sums_zero,A.step.zero_sum h]
      exact sum_causal hu
    | succ k =>
      rw [sums_succ]
      exact hl k

end Cut
end TensorWightman.QFT.Lists
end
end

section
/-! Adjoint identity for an unrestricted pair of Wightman distributions
on the common domain, with reversal of momenta on the left block. -/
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

open Lists (Cut)
open Tests (tensor)
variable {m l : ℕ} (D : Cut n m l)

open Schwartz (S)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def conjugate (f : S X) : S X where
  toFun := Complex.conjLIE ∘ f
  smooth' := Complex.conjCLE.contDiff.comp f.smooth'
  decay' k j := by
    refine ⟨SchwartzMap.seminorm ℂ k j f,fun x => ?_⟩
    rw [Complex.conjLIE.norm_iteratedFDeriv_comp_left]
    exact SchwartzMap.le_seminorm ℂ k j f x

def sharp : S X →L⋆[ℂ] S X where
  toFun := conjugate
  map_add' f g := SchwartzMap.ext fun x => map_add (starRingEnd ℂ) (f x) (g x)
  map_smul' c f := SchwartzMap.ext fun x => map_mul (starRingEnd ℂ) c (f x)
  cont := by
    apply continuous_iff_continuousAt.mpr
    intro f
    apply ((schwartz_withSeminorms ℂ X ℂ).tendsto_nhds _ _).mpr
    rintro ⟨k,j⟩ ε hε
    have ht := (schwartz_withSeminorms ℂ X ℂ).tendsto_nhds _ _ |>.mp
      (tendsto_id (x := 𝓝 f)) (k,j) ε hε
    filter_upwards [ht] with g hg
    have he : conjugate g - conjugate f = conjugate (g-f) :=
      SchwartzMap.ext fun p => (map_sub (starRingEnd ℂ) (g p) (f p)).symm
    change sn k j (conjugate g - conjugate f) < ε
    rw [he]
    refine lt_of_le_of_lt ?_ hg
    apply SchwartzMap.seminorm_le_bound ℂ _ _ _ (apply_nonneg _ _)
    intro x
    change ‖x‖^k * ‖iteratedFDeriv ℝ j (Complex.conjLIE ∘ ⇑(g-f : S X)) x‖ ≤ _
    rw [Complex.conjLIE.norm_iteratedFDeriv_comp_left]
    exact SchwartzMap.le_seminorm ℂ k j (g-f) x

def reflected (f : Test) := forward (Corr.adj (fromMom f))
lemma reflected_smear (f : Test) : smear (reflected f) = Corr.adj (smear f) := by
  change adapt (fromMom (forward (Corr.adj (fromMom f)))) = Corr.adj (adapt (fromMom f))
  rw [Corr.right,adapt_adj]

lemma reflected_apply (f : Test) (p : Four) : reflected f p = conj (f (-p)) := by
  have h := congrArg (fun u : Test => u (-p)) (Corr.left f)
  refine Eq.trans ?_ (congrArg (starRingEnd ℂ) h)
  rw [reflected,Corr.forward_apply,Corr.forward_apply,← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  rw [Corr.adj_apply,map_mul,char_comm _ (-p),Corr.neg_character,starRingEnd_self_apply,char_comm]

lemma empty_letters (W : System d L) (u : Fin 0 → L) (f : Fin 0 → SpaceTest) :
    W.letters u f = W.Ω := by simp only [letters,List.ofFn_zero,word]

def stitch (W : System d L) (i : Fin n → L) (j : Fin m → L) :=
  D.join (W.adjointLabel ∘ i) j

lemma cross (W : System d L) (i : Fin n → L) (j : Fin m → L)
    (f : Fin n → Test) (g : Fin m → Test) :
    ⟪(W.letters i (smear ∘ f) : E),(W.letters j (smear ∘ g) : E)⟫_ℂ =
      ⟪d.o.Ω,(W.letters (W.stitch D i j) (smear ∘ (D.join (reflected ∘ f) g)) : E)⟫_ℂ := by
  induction D with
  | start m => rw [empty_letters]; rfl
  | step C ih =>
    have h := ih (Fin.tail i) (Fin.cons (W.adjointLabel (i 0)) j) (Fin.tail f)
      (Fin.cons (reflected (f 0)) g)
    rw [W.cons,W.adjoint]
    refine Eq.trans ?_ h
    rw [W.cons (Fin.cons _ _),Fin.cons_zero,Fin.tail_cons]
    simp only [comp_apply,Fin.cons_zero,reflected_smear]
    rfl

def combine := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (F := ℂ) D.pair
def glued (F : RawTest n) (G : RawTest m) := combine D (tensor (sharp F) G)

lemma glued_apply (F : RawTest n) (G : RawTest m) (p : Points l) :
    glued D F G p = conj (F (D.pair p).1) * G (D.pair p).2 := rfl

lemma glued_element (f : Fin n → Test) (g : Fin m → Test) :
    glued D (Lists.simple f) (Lists.simple g) =
      Lists.simple (D.join (reflected ∘ f) g) := by
  apply SchwartzMap.ext
  intro p
  rw [glued_apply]
  induction D with
  | start m =>
    rw [Lists.simple_eval,Finset.prod_of_isEmpty,map_one,one_mul]
    rfl
  | step C ih =>
    have h := ih (Fin.tail f) (Fin.cons (reflected (f 0)) g) p
    refine Eq.trans ?_ h
    simp only [Lists.simple_eval,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,reflected_apply,
      map_mul]
    rw [mul_assoc,mul_left_comm]
    rfl

def crossForm (W : System d L) (i : Fin n → L) (j : Fin m → L) :=
  ((innerSL ℂ d.o.Ω).comp (W.positions (W.stitch D i j))).comp (combine D)

theorem adjoint_kernel (W : System d L) (i : Fin n → L) (j : Fin m → L)
    (F : RawTest n) (G : RawTest m) :
    ⟪W.positions i F,W.positions j G⟫_ℂ =
      ⟪d.o.Ω,W.positions (W.stitch D i j) (glued D F G)⟫_ℂ := by
  let H := W.crossForm D i j
  have h (f : Fin n → Test) :
      (innerSL ℂ (W.positions i (Lists.simple f))).comp (W.positions j) =
      H.comp (Tests.tensorRight (sharp (Lists.simple f))) := by
    apply Lists.ext
    intro g
    change ⟪W.positions i (Lists.simple f),W.positions j (Lists.simple g)⟫_ℂ =
      ⟪d.o.Ω,W.positions (W.stitch D i j) (glued D (Lists.simple f) (Lists.simple g))⟫_ℂ
    rw [glued_element,W.product,W.product,W.product]
    exact W.cross D i j f g
  have he : ((innerSL ℂ).flip (W.positions j G)).comp (W.positions i) =
      (H.comp (Tests.tensorLeft G)).comp sharp := by
    apply ContinuousLinearMap.ext_on (Lists.dense n)
    rintro _ ⟨f,rfl⟩
    exact congrArg (fun T : RawTest m →L[ℂ] ℂ => T G) (h f)
  exact congrArg (fun T : RawTest n →L⋆[ℂ] ℂ => T F) he

end TensorWightman.QFT.Wightman.System
end
end

section
/-! The Euclidean gap list of a reflected left word followed by
a right word. The first gap is a dummy positive gap for the vacuum. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Lists
open Profile Tube
variable {n m l : ℕ}

namespace Cut
open Wightman.System (prepend lower)
open Corr (rt)
variable (D : Cut n m l)

def absorb (x : Four) : {m : ℕ} → Points m → Points m
  | 0,y => y
  | _+1,y => prepend (y 0 - rt x) (Fin.tail y)

def anchor : {m : ℕ} → Points m → Points m
  | 0,y => y
  | _+1,y => prepend (1,0) (Fin.tail y)

def fuse : {n m l : ℕ} → Cut n m l → Points n → Points m → Points l
  | _,_,_,start _,_,y => anchor y
  | _,_,_,step C,x,y => C.fuse (Fin.tail x) (prepend 0 (absorb (x 0) y))

def ready (y : Points m) := ∀ k, 0 ≤ (y k).1 ∧ (k.val ≠ 0 → 0 < (y k).1)

lemma anchor_pos {y : Points m} (hy : ready y) : anchor y ∈ positive m := by
  cases m with
  | zero => exact fun k => Fin.elim0 k
  | succ m =>
    exact Wightman.System.positive_prepend (x := (1,0)) zero_lt_one
      (fun k => (hy k.succ).2 (by simp))

lemma absorb_pos {y : Points m} (hy : ready y) {x : Four} (hx : 0 < x.1) :
    absorb x y ∈ positive m := by
  cases m with
  | zero => exact fun k => Fin.elim0 k
  | succ m =>
    have h : 0 < (y 0 - rt x).1 := by
      change 0 < (y 0).1 - -x.1
      rw [sub_neg_eq_add]
      exact add_pos_of_nonneg_of_pos (hy 0).1 hx
    exact Wightman.System.positive_prepend h (fun j => (hy j.succ).2 (by simp))

theorem strict {x : Points n} {y : Points m} (hx : x ∈ positive n) (hy : ready y) :
    D.fuse x y ∈ positive l := by
  induction D with
  | start _ => exact anchor_pos hy
  | step C ih =>
    rw [fuse]
    apply ih (fun j => hx j.succ)
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨le_rfl,fun hn => (hn rfl).elim⟩
    | succ k =>
      have h := absorb_pos hy (hx 0) k
      exact ⟨h.le,fun _ => h⟩

lemma fuse_positive {x : Points n} {y : Points m} (hx : x ∈ positive n) (hy : y ∈ positive m) :
    D.fuse x y ∈ positive l :=
  D.strict hx (fun k => ⟨(hy k).le,fun _ => hy k⟩)

def term (x p : Four) := Cone.exponent 1 (Pair.single x) (Corr.down p)
def energy (x p : Points n) := Cone.exponent n x (lower n (sums p))

lemma energy_split (x p : Points (n+1)) : energy x p =
    term (x 0) (∑ k, p k) + energy (Fin.tail x) (Fin.tail p) := by
  rw [energy,Wightman.System.scalar_split,← sums_zero]
  rfl

lemma term_zero (x : Four) : term x 0 = 0 := by rw [term,map_zero,map_zero]
lemma zero_term (p : Four) : term 0 p = 0 := by
  have hz : Pair.single 0 = 0 := rfl
  rw [term,hz,map_zero]
  rfl

lemma energy_anchor (y p : Points m) (hp : ∑ k, p k = 0) :
    energy (anchor y) p = energy y p := by
  cases m with
  | zero => rfl
  | succ m =>
    rw [energy_split,energy_split y,hp,term_zero,term_zero]
    rfl

lemma energy_absorb (x : Four) (y p : Points m) :
    energy (absorb x y) p = conj (term x (∑ k, p k)) + energy y p := by
  cases m with
  | zero =>
    rw [Finset.sum_of_isEmpty,term_zero,map_zero,zero_add]
    rfl
  | succ m =>
    rw [energy_split,energy_split y]
    change term (y 0 - rt x) _ + energy (Fin.tail y) (Fin.tail p) = _
    rw [term,Corr.rt_exp,add_assoc]
    rfl

lemma transfer (x : Four) (y : Points m) (q : Points (m+1)) :
    energy (prepend 0 (absorb x y)) q =
      conj (term x (∑ k, Fin.tail q k)) + energy y (Fin.tail q) := by
  rw [energy_split]
  change term 0 _ + energy (absorb x y) (Fin.tail q) = _
  rw [zero_term,zero_add,energy_absorb]

theorem reflection (x : Points n) (y : Points m) (p : Points l) (hp : ∑ k, p k = 0) :
    energy (D.fuse x y) p =
      conj (energy x (D.pair p).1) + energy y (D.pair p).2 := by
  induction D with
  | start m =>
    rw [fuse,energy_anchor y p hp]
    have h0 : energy x ((start m).pair p).1 = 0 := by
      have he : sums ((start m).pair p).1 = 0 := Subsingleton.elim _ _
      rw [energy,he,map_zero,map_zero]
    rw [h0,map_zero,zero_add]
    rfl
  | step C ih =>
    rw [fuse,ih _ _ p hp,transfer,energy_split x,C.step.zero_sum hp,map_add]
    rw [← add_assoc,add_comm (conj (energy _ _))]
    rfl

end Cut
end TensorWightman.QFT.Lists
end
end

section
/-! The OS Gram identity on both open half-spaces for arbitrary
strictly ordered finite words. The same Wick factors apply in every rank. -/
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

open Lists (Cut)
open Tests (tensor)
variable {m l : ℕ} (D : Cut n m l)

def positionTest (y : Points n) := Lists.pull n (flip n (euclideanTest y))
def positionsAtZero (p : Points n) := (Lists.gaps n).symm (reset p)

lemma zero_cont (n : ℕ) : Continuous (@positionsAtZero n) :=
  (Lists.gaps n).symm.continuous.comp (reset_continuous n)

lemma zero_carrier {p : Points n} (h : p ∈ causal n) :
    Lists.sums (positionsAtZero p) ∈ causal n := by
  have hh : Lists.gaps n (positionsAtZero p) = reset p := (Lists.gaps n).apply_symm_apply _
  change Lists.gaps n (positionsAtZero p) ∈ causal n
  rw [hh]
  exact reset_causal h

lemma position_germ {x : Points n} (hx : x ∈ positive n) {p : Points n}
    (hp : Lists.sums p ∈ causal n) :
    ⇑(positionTest x) =ᶠ[𝓝 p] (fun r => Complex.exp (Cut.energy x r)) := by
  have he : lower n (Lists.gaps n p) ∈ causal n := fun i => Corr.down_future (hp i) 0
  exact (Residual.packet_near (Cone.damping hx) (causal_sub n he)).comp_tendsto
    (((lower n).continuous.comp (Lists.gaps n).continuous).tendsto p)

lemma stitch_germ {x : Points n} {y : Points m} (hx : x ∈ positive n) (hy : y ∈ positive m)
    {p : Points l} (hp : p ∈ causal l) :
    (fun q => glued D (positionTest x) (positionTest y) (positionsAtZero q)) =ᶠ[𝓝 p]
    (fun q => positionTest (D.fuse x y) (positionsAtZero q)) := by
  have h := zero_carrier hp
  have hc := D.carriers (zero_total p) h
  have ht := D.pair.continuous.comp (zero_cont l)
  filter_upwards [(position_germ hx hc.1).comp_tendsto (ht.fst.tendsto p),
    (position_germ hy hc.2).comp_tendsto (ht.snd.tendsto p),
    (position_germ (D.fuse_positive hx hy) h).comp_tendsto ((zero_cont l).tendsto p)]
      with q h₁ h₂ h₃
  rw [glued_apply]
  refine Eq.trans (congrArg₂ (· * ·) (congrArg (starRingEnd ℂ) h₁) h₂) (Eq.trans ?_ h₃.symm)
  simp only [comp_apply,← Complex.exp_conj,← Complex.exp_add]
  exact congrArg Complex.exp (D.reflection x y _ (zero_total q)).symm

lemma push_expected (W : System d L) (i : Fin n → L) (F : RawTest n) :
    W.expected i (Lists.push n F) = ⟪d.o.Ω,W.positions i F⟫_ℂ := by
  change ⟪d.o.Ω,W.positions i (Lists.pull n (Lists.push n F))⟫_ℂ = _
  rw [Lists.pull_push]

theorem gram (hw : W.Fixed) (i : Fin n → L) (j : Fin m → L)
    {x : Points n} {y : Points m} (hx : x ∈ positive n) (hy : y ∈ positive m) :
    ⟪W.point i x,W.point j y⟫_ℂ =
      ⟪d.o.Ω,W.point (W.stitch D i j) (D.fuse x y)⟫_ℂ := by
  refine (W.adjoint_kernel D i j (positionTest x) (positionTest y)).trans ?_
  refine (W.push_expected _ _).symm.trans (Eq.trans ?_
    (W.push_expected (W.stitch D i j) (positionTest (D.fuse x y))))
  exact slice_eq hw _ (fun _ hp => stitch_germ D hx hy hp)

end TensorWightman.QFT.Wightman.System

namespace TensorWightman.QFT.Lists.Cut
variable {X Y : Type} {n m l : ℕ} (D : Cut n m l)
lemma join_map (f : X → Y) (a : Fin n → X) (b : Fin m → X) :
    f ∘ D.join a b = D.join (f ∘ a) (f ∘ b) := by
  induction D with
  | start _ => rfl
  | step A ih =>
    rw [join,ih,join]
    apply congrArg (A.join (f ∘ Fin.tail a))
    funext k
    cases k using Fin.cases <;> rfl
end TensorWightman.QFT.Lists.Cut

namespace TensorWightman.QFT.Wightman.Multiplet
open Profile Tube
open Lists (Cut)
open Fields (Args)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : System d L} {n m l : ℕ}
    {Tag : Type} {r : Tag → ℕ} (M : Multiplet W r)
    (D : Cut n m l)

def state (u : Fin n → Args r) := W.point (M.label ∘ u)
def reflected (u : Fin n → Args r) (v : Fin m → Args r) :=
  D.join (Fields.T ∘ Fields.adj ∘ u) v

theorem labels (u : Fin n → Args r) (v : Fin m → Args r) :
    M.label ∘ reflected D u v = W.stitch D (M.label ∘ u) (M.label ∘ v) := by
  rw [reflected,D.join_map,System.stitch]
  exact congrArg (fun z => D.join z (M.label ∘ v))
    (funext fun k => (M.adj_label (u k)).symm)

theorem time (hw : W.Fixed) (u : Fin n → Args r) (v : Fin m → Args r)
    {x : Points n} {y : Points m} (hx : x ∈ positive n) (hy : y ∈ positive m) :
    M.reading (reflected D u v) (D.fuse x y) = ⟪M.state u x,M.state v y⟫_ℂ := by
  rw [state,state,System.gram D hw _ _ hx hy,← M.labels D]
  rfl

def spaceReflected (a : Axis) (u : Fin n → Args r) (v : Fin m → Args r) :=
  D.join (Fields.X a ∘ Fields.adj ∘ u) v

def reorient (a : Axis) (u : Fin n → Args r) := Corr.toTime a ∘ u

lemma reoriented (a : Axis) (u : Fin n → Args r) (v : Fin m → Args r) :
    reorient a (spaceReflected D a u v) =
      reflected D (reorient a u) (reorient a v) := by
  rw [reorient,spaceReflected,D.join_map,reflected]
  apply congrArg (fun z => D.join z (reorient a v))
  funext k
  change Corr.toTime a (Fields.X a (Fields.adj (u k))) =
    Fields.T (Fields.adj (Corr.toTime a (u k)))
  have h := (Fields.reflected a (Corr.toTime a (u k))).2.1
  rw [Corr.toTime_inv] at h
  rw [← h,Corr.toTime,Fields.turn_sum,neg_add_cancel,Fields.turn_zero]

def beyond (a : Axis) (x : Points n) := ∀ k, 0 < Pairing.dot a.e (x k).2
def spaceState (a : Axis) (u : Fin n → Args r) (x : Points n) :=
  M.state (reorient a u) (a.rotate x (π/2))
def spaceReading (a : Axis) (u : Fin n → Args r) (x : Points n) :=
  M.reading (reorient a u) (a.rotate x (π/2))

lemma rotate_positive (a : Axis) {x : Points n} (hx : beyond a x) :
    a.rotate x (π/2) ∈ positive n := by
  intro k
  simpa only [a.rotate_time,Real.cos_pi_div_two,Real.sin_pi_div_two,zero_mul,one_mul,
    zero_add] using hx k

/-- The spatial ordering is another chart of the same function wherever
both orderings are strict and agree. -/
theorem overlap (hw : W.Fixed) (a : Axis) (u : Fin n → Args r)
    {x : Points n} (hx : x ∈ positive n) (ha : beyond a x) :
    M.spaceReading a u x = M.reading u x := by
  rw [spaceReading,M.quarter hw a _ hx ha]
  exact congrArg (fun w => M.reading w x) (funext fun j => Corr.toTime_inv a (u j))

theorem space (hw : W.Fixed) (a : Axis) (u : Fin n → Args r) (v : Fin m → Args r)
    {x : Points n} {y : Points m} (hx : beyond a x) (hy : beyond a y) :
    M.reading (reorient a (spaceReflected D a u v))
      (D.fuse (a.rotate x (π/2)) (a.rotate y (π/2))) =
      ⟪M.spaceState a u x,M.spaceState a v y⟫_ℂ := by
  rw [reoriented]
  exact M.time D hw _ _ (rotate_positive a hx) (rotate_positive a hy)

variable {I : Type} {N : I → ℕ}

/-- Arbitrary finite Gram tests. The words need not have equal length. -/
theorem time_positive (hw : W.Fixed)
    (u : ∀ i, Fin (N i) → Args r) {x : ∀ i, Points (N i)} (hx : ∀ i, x i ∈ positive (N i)) :
    Corr.Positive (fun i j =>
      let C := Cut.atLength (N i) (N j)
      M.reading (reflected C (u i) (u j)) (C.fuse (x i) (x j))) :=
  Corr.gram (fun i => M.state (u i) (x i)) (fun i j =>
    M.time (Cut.atLength _ _) hw _ _ (hx i) (hx j))

theorem space_positive (hw : W.Fixed) (a : Axis)
    (u : ∀ i, Fin (N i) → Args r) {x : ∀ i, Points (N i)} (hx : ∀ i, beyond a (x i)) :
    Corr.Positive (fun i j =>
      let C := Cut.atLength (N i) (N j)
      M.reading (reorient a (spaceReflected C a (u i) (u j)))
        (C.fuse (a.rotate (x i) (π/2)) (a.rotate (x j) (π/2)))) :=
  Corr.gram (fun i => M.spaceState a (u i) (x i)) (fun i j =>
    M.space (Cut.atLength _ _) hw a _ _ (hx i) (hx j))

end TensorWightman.QFT.Wightman.Multiplet

namespace TensorWightman.QFT.Wightman.System
open Profile Tube
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : System d L} {n : ℕ}

lemma initial_value {a : Four} (ha : 0 < a.1) :
    Corr.onMom (Corr.oneTest a) 0 = 1 := by
  rw [Corr.onMom_apply,Corr.one_value ha (show 0 ∈ cone from zero_future),map_zero,
    map_zero,Complex.exp_zero]

theorem independent (hw : W.Fixed) (i : Fin (n+1) → L)
    {a b : Four} {y : Points n} (ha : 0 < a.1) (hb : 0 < b.1) (hy : y ∈ positive n) :
    ⟪d.o.Ω,W.point i (prepend a y)⟫_ℂ =
    ⟪d.o.Ω,W.point i (prepend b y)⟫_ℂ := by
  rw [factor hw i (positive_prepend ha hy),factor hw i (positive_prepend hb hy)]
  exact vacuum_leading hw i (flip n (euclideanTest y))
    (Corr.onMom (Corr.oneTest a)) (Corr.onMom (Corr.oneTest b))
    ((initial_value ha).trans (initial_value hb).symm)
end TensorWightman.QFT.Wightman.System
end
end
