module

public import TensorWightman.Evaluation
public import TensorWightman.LocalSpectrum

@[expose] public section

/-! Local cyclicity, separation and single-field tests. -/
section
/-! Local cyclicity in every nonempty open region. Positivity of
energy alone propagates the zero of each translated suffix. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Reeh
open Profile Last Last.Bochner
open Reconstruction
open Corr (SpaceTest)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {M : Motion E} {V : Cyclic W.kernel E}
open Cluster
variable {U : Set H4} {u : E} {l r : Words L} {G : Set L} {N : ℕ}
def Kills (V : Cyclic W.kernel E) (u : E) (U : Set H4) (l : Words L) :=
  ∀ r, Localized U r → ⟪u,V.ket (l ++ r)⟫_ℂ = 0

namespace Spectrum
variable (s : Spectrum M V) (hu : IsOpen U)
include s hu

lemma translate (h : Kills V u U l) (hr : Localized U r) (z : H4) :
    ⟪u,V.ket (l ++ shiftWord z r)⟫_ℂ = 0 := by
  apply s.unique (x := 0)
  filter_upwards [local_shifts hu hr] with y hy
  exact h _ hy

lemma one (h : Kills V u U l) (hr : Localized U r)
    (i : L) (f : SpaceTest) (hf : Inside U f) (z : H4) :
    ⟪u,V.ket (l ++ (i,shiftTest z f)::r)⟫_ℂ = 0 := by
  let p := l ++ [(i,shiftTest z f)]
  have he : ∀ᶠ y in 𝓝 z, ⟪u,V.ket (p ++ shiftWord y r)⟫_ℂ = 0 := by
    have ht : Tendsto (fun y => y-z) (𝓝 z) (𝓝 0) := by
      simpa using! (tendsto_id (x := 𝓝 z)).sub (tendsto_const_nhds (x := z))
    filter_upwards [ht.eventually (local_shifts hu hr)] with y hy
    have hh := s.translate hu h
      ((localized_cons (a := (i,f))).mpr ⟨hf,hy⟩) z
    rw [shift_cons,← word_add,add_sub_cancel] at hh
    simpa only [p,List.append_assoc,List.cons_append,List.nil_append] using! hh
  simpa only [p,List.append_assoc,List.cons_append,List.nil_append,word_zero] using!
    s.unique u p r he 0

variable (hne : U.Nonempty)
include hne

lemma next (h : Kills V u U l) (i : L) (f : SpaceTest) :
    Kills V u U (l ++ [(i,f)]) := by
  intro r hr
  have he := shifted_samples hu hne ((innerSL ℂ u).comp (vectorSlot V l r i))
    (fun g hg z => s.one hu h hr i g hg z) f
  rw [List.append_assoc]
  exact he

theorem unrestricted (h : Kills V u U l) (p : Words L) :
    ⟪u,V.ket (l ++ p)⟫_ℂ = 0 := by
  induction p generalizing l with
  | nil => exact h [] (by simp [Localized])
  | cons a p ih =>
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using!
      ih (s.next hu hne h a.1 a.2)

theorem separates (h : ∀ p, Localized U p → ⟪u,V.ket p⟫_ℂ = 0) : u = 0 := by
  apply V.total.test
  intro p
  rw [← inner_conj_symm,show ⟪u,V.ket p⟫_ℂ = 0 from s.unrestricted hu hne (u := u) (l := []) h p,map_zero]

end Spectrum

omit [AddCommGroup L] [Module ℂ L] in
lemma total_of_inner {I : Type} {v : I → E}
    (h : ∀ u, (∀ i, ⟪u,v i⟫_ℂ = 0) → u = 0) : Total v := by
  let P := Submodule.span ℂ (range v)
  have he : P.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff]
    apply eq_bot_iff.mpr
    intro u hu
    refine (Submodule.mem_bot ℂ).mpr (h u (fun i => ?_))
    have hi : ⟪v i,u⟫_ℂ = 0 := hu _ (Submodule.subset_span ⟨i,rfl⟩)
    rw [← inner_conj_symm,hi,map_zero]
  intro x
  change x ∈ P.topologicalClosure
  rw [he]
  exact Submodule.mem_top

theorem Spectrum.reeh_schlieder (s : Spectrum M V) (hu : IsOpen U) (hne : U.Nonempty) :
    Total (fun p : {p : Words L // Localized U p} => V.ket p.1) :=
  total_of_inner (fun _ h => s.separates hu hne (fun p hp => h ⟨p,hp⟩))

end TensorWightman.QFT.Reeh
end
end

section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Reeh
open Profile Last Last.Bochner
open Reconstruction Cluster
open Corr (SpaceTest)
open ChargeBoundary
variable {L : Type} {U : Set H4} {f : SpaceTest} {x y : H4} {N : ℕ}
open Metric

lemma sample_vanish (hu : IsOpen U) (D : SpaceTest →L[ℂ] ℂ)
    (h : ∀ f ∈ samples N, tsupport f ⊆ U → D f = 0)
    {k : ℕ} (hk : N ≤ k) (hx : Inside U (shiftTest x (center k))) :
    D (shiftTest x (center k)) = 0 := by
  let G (y : H4) := D (shiftTest y (center k))
  have hc : Continuous G := D.continuous.comp (shift_continuous _)
  by_contra hn
  have hh : Tendsto (fun y => y-x) (𝓝 x) (𝓝 0) := by
    simpa using! (tendsto_id (x := 𝓝 x)).sub (tendsto_const_nhds (x := x))
  have he : ∀ᶠ y in 𝓝 x, G y ≠ 0 ∧ Inside U (shiftTest y (center k)) := by
    filter_upwards [hc.continuousAt.eventually (eventually_ne_nhds (show G x ≠ 0 from hn)),
      hh.eventually (shift_inside hu hx)] with y hy ha
    rw [← shift_add,sub_add_cancel] at ha
    exact ⟨hy,ha⟩
  obtain ⟨S,hS,ho,hx⟩ := _root_.mem_nhds_iff.mp he
  obtain ⟨j,hj₀⟩ := (TopologicalSpace.denseRange_denseSeq H4).exists_mem_open ho ⟨x,hx⟩
  have hj := hS hj₀
  exact hj.1 (h _ ⟨(j,k-N),by simp [Nat.add_sub_of_le hk]⟩ hj.2.2)

theorem local_determine (hu : IsOpen U) (D : SpaceTest →L[ℂ] ℂ)
    (h : ∀ g ∈ samples N, tsupport g ⊆ U → D g = 0) (hf : Inside U f) : D f = 0 := by
  obtain ⟨r,hr,hs⟩ := hf.1.exists_thickening_subset_open hu hf.2
  apply tendsto_nhds_unique (smooth_limit_test D f)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop N,center_small (ball_mem_nhds (0:H4) hr)] with k hk h₀
  rw [convolution_swap,convolution_apply]
  symm
  apply integral_eq_zero_of_ae
  filter_upwards with x
  rw [Pi.zero_apply]
  by_cases hx : f x = 0
  · rw [hx,zero_mul]
  have hb : Inside U (shiftTest x (center k)) := by
    refine ⟨shift_compact _ (center_compact _),fun y hy => hs
      (mem_thickening_iff.mpr ⟨x,subset_tsupport f hx,?_⟩)⟩
    rw [dist_eq_norm]
    simpa only [mem_ball,dist_zero_right] using! h₀ (shift_support _ _ hy)
  rw [sample_vanish hu D h hk hb,mul_zero]

def smears (U : Set H4) (N : ℕ) := {f ∈ samples N | tsupport f ⊆ U}

theorem smears_countable (U : Set H4) (N : ℕ) : (smears U N).Countable :=
  (samples_countable N).mono (fun _ h => h.1)

lemma smears_inside {f : SpaceTest} (hf : f ∈ smears U N) : Inside U f :=
  ⟨(samples_shape hf.1).1,hf.2⟩

variable [AddCommGroup L] [Module ℂ L] {G : Set L}

theorem local_insert (hu : IsOpen U) (hg : Submodule.span ℂ G = ⊤)
    (F : L →ₗ[ℂ] SpaceTest →L[ℂ] ℂ)
    (h : ∀ i ∈ G, ∀ f ∈ smears U N, F i f = 0) (i : L) (hf : Inside U f) : F i f = 0 := by
  have he (j : L) (hj : j ∈ G) : F j f = 0 :=
    local_determine (N := N) hu (F j) (fun g h₁ h₂ => h _ hj g ⟨h₁,h₂⟩) hf
  have hi : i ∈ Submodule.span ℂ G := hg.symm ▸ Submodule.mem_top
  refine TensorWightman.span_induction (p := fun j => F j f = 0) hi he ?_ ?_ ?_
  · simp only [map_zero,zero_apply]
  · intro j k hj hk
    rw [map_add,add_apply,hj,hk,add_zero]
  · intro c j hj
    rw [_root_.map_smul,smul_apply,hj,smul_zero]

end TensorWightman.QFT.Reeh
end
end

section
/-! A local total family with fixed nonnegative normalized smears.
The labels need only span. No covariance under boosts is used. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Reeh
open Profile Last Last.Bochner
open Reconstruction
open Corr (SpaceTest)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {M : Motion E} {V : Cyclic W.kernel E}
open Cluster
variable {U : Set H4} {u : E} {l r : Words L} {G : Set L} {N : ℕ}
theorem local_words (hu : IsOpen U) (hg : Submodule.span ℂ G = ⊤)
    {c : Words L → ℂ} (hc : Slots c)
    (h : ∀ p, Cluster.Sample G (smears U N) p → c p = 0) (r : Words L)
    (hr : Localized U r) : c r = 0 := by
  suffices ∀ p, Cluster.Sample G (smears U N) p → c (p ++ r) = 0 from this [] (by simp [Cluster.Sample])
  induction r with
  | nil => simpa using! h
  | cons a r ih =>
    intro p hp
    obtain ⟨hf,hr⟩ := localized_cons.mp hr
    obtain ⟨F,hF⟩ := hc p r
    rw [hF]
    refine local_insert (N := N) hu hg F ?_ _ hf
    intro j hj g hq
    rw [← hF]
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using!
      ih hr _ (sample_append hp hj hq)

omit [AddCommGroup L] [Module ℂ L] in
theorem countable_words {X : Set SpaceTest} (hg : G.Countable) (hx : X.Countable) :
    {p | Cluster.Sample G X p}.Countable := by
  let Y := G ×ˢ X
  have : Countable Y := hg.prod hx
  have : Encodable Y := Encodable.ofCountable _
  let collapse (p : List Y) : Words L := p.map Subtype.val
  apply (countable_range collapse).mono
  intro p hp
  have he : Cluster.Sample G X p := hp
  clear hp
  induction p with
  | nil => exact ⟨[],rfl⟩
  | cons a p ih =>
    have ha : a ∈ Y := he a (List.mem_cons_self)
    obtain ⟨q,rfl⟩ := ih (fun b hb => he b (List.mem_cons_of_mem _ hb))
    exact ⟨⟨a,ha⟩::q,rfl⟩

def selected (G : Set L) (U : Set H4) (N : ℕ) := {p | Cluster.Sample G (smears U N) p}

omit [AddCommGroup L] [Module ℂ L] in
theorem countable_selected (hg : G.Countable) (U : Set H4) (N : ℕ) :
    (selected G U N).Countable := countable_words hg (smears_countable U N)

theorem Spectrum.sampled_total (s : Spectrum M V) (hu : IsOpen U) (hne : U.Nonempty)
    (hg : Submodule.span ℂ G = ⊤) (N : ℕ) :
    Total (fun p : selected G U N => V.ket p.1) := by
  apply total_of_inner
  intro u h
  exact s.separates hu hne (local_words (N := N) hu hg
    (vector_slots V (innerSL ℂ u)) (fun p hp => h ⟨p,hp⟩))

omit [AddCommGroup L] [Module ℂ L] in
lemma selected_local {p : Words L} (hp : p ∈ selected G U N) : Localized U p :=
  fun a ha => smears_inside (hp a ha).2

theorem Spectrum.excited (s : Spectrum M V) (hu : IsOpen U) (hne : U.Nonempty)
    (hg : Submodule.span ℂ G = ⊤) (N : ℕ) : W.Excited ↔
    ∃ p ∈ selected G U N, W.W (dagger W.A p ++ p) ≠ conj (W.W p) * W.W p := by
  refine ⟨fun he => ?_,fun ⟨p,_,hp⟩ => ⟨p,hp⟩⟩
  obtain ⟨p,hp⟩ := he
  by_contra ha
  have hq : V.vacuum.Q = 0 := (s.sampled_total hu hne hg N).annihilates
    (fun q => (V.projection_iff q.1).mpr (by_contra fun hh => ha ⟨q.1,q.2,hh⟩))
  exact hp ((V.projection_iff _).mp (DFunLike.congr_fun hq _))

end TensorWightman.QFT.Reeh
end
end

section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Reeh
open Profile Last Last.Bochner
open Reconstruction
open Corr (SpaceTest)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {M : Motion E} {V : Cyclic W.kernel E}
open Cluster
variable {U : Set H4} {u : E} {l r : Words L} {G : Set L} {N : ℕ}
open Wightman
variable {I : Type} [Fintype I] {p : I → Words L} {c : I → ℂ}
def exterior (B : ℝ) := {x | B < margin x}
def Within (B : ℝ) (p : Words L) :=
  ∀ a ∈ p, HasCompactSupport ⇑a.2 ∧ ∀ x ∈ tsupport a.2, extent x ≤ B

lemma exterior_open (B : ℝ) : IsOpen (exterior B) :=
  isOpen_lt continuous_const (spaceMap.continuous.norm.sub
    (show Continuous (fun x : H4 => |x 3|) by fun_prop))

lemma exterior_inhabited (B : ℝ) : (exterior B).Nonempty := by
  obtain ⟨n,hn⟩ := (ray_escapes.eventually (eventually_gt_atTop B)).exists
  exact ⟨ray n,hn⟩

omit [AddCommGroup L] [Module ℂ L] in
lemma eventually_within {q : Words L} (h : Compact q) :
    ∀ᶠ B : ℝ in atTop, Within B q := by
  induction q with
  | nil => simp [Within]
  | cons a q ih =>
    obtain ⟨ha,hq⟩ := compact_cons.mp h
    obtain ⟨K,hK⟩ := ha.exists_bound_of_continuousOn extent_cont.continuousOn
    filter_upwards [eventually_ge_atTop K,ih hq] with B hb hr b h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨ha,fun x hx => (le_abs_self _).trans ((hK x hx).trans hb)⟩
    exact hr _ h

variable {B : ℝ} (hl : W.Local)
include hl

lemma exterior_letter {a : L × SpaceTest} (ha : HasCompactSupport ⇑a.2)
    (hb : ∀ x ∈ tsupport a.2, extent x ≤ B)
    (hr : Localized (exterior B) r) (l q : Words L) :
    W.W (l ++ a :: (r ++ q)) = W.W (l ++ r ++ a :: q) := by
  induction r generalizing l with
  | nil => simp
  | cons b r ih =>
    obtain ⟨hg,hr⟩ := localized_cons.mp hr
    have hs : Separate a.2 b.2 := fun x hx y hy =>
      outside_cone ((hb x hx).trans_lt (hg.2 hy))
    rw [List.cons_append,hl a.1 b.1 _ _ ha hg.1 hs]
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using! ih hr (l ++ [b])

theorem exterior_pair {a : Words L} (ha : Within B a)
    (hr : Localized (exterior B) r) (l : Words L) :
    W.W (l ++ a ++ r) = W.W (l ++ r ++ a) := by
  induction a generalizing l with
  | nil => simp
  | cons b a ih =>
    have hb := ha b (List.mem_cons_self)
    have he := ih (fun j hj => ha _ (List.mem_cons_of_mem _ hj)) (l ++ [b])
    have hh := exterior_letter hl hb.1 hb.2 hr l a
    simp only [List.append_assoc,List.cons_append,List.nil_append] at he hh ⊢
    exact he.trans hh

theorem common_exterior (hp : ∀ i, Compact (p i)) :
    ∃ U : Set H4, IsOpen U ∧ U.Nonempty ∧ ∀ r, Localized U r → ∀ l i,
      W.W (l ++ p i ++ r) = W.W (l ++ r ++ p i) := by
  obtain ⟨B,hB⟩ := (eventually_all.mpr (fun i => eventually_within (hp i))).exists
  exact ⟨exterior B,exterior_open _,exterior_inhabited _,fun _ hr l i => exterior_pair hl (hB i) hr l⟩

end TensorWightman.QFT.Reeh
end
end

section
/-! The vacuum is separating for compactly supported polynomial
identities. One squared norm computed entirely from vacuum values
determines every matrix element with arbitrary spectators. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Reeh
open Profile Last Last.Bochner
open Reconstruction
open Corr (SpaceTest)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {M : Motion E} {V : Cyclic W.kernel E}
open Cluster
variable {U : Set H4} {u : E} {l r : Words L} {G : Set L} {N : ℕ}
open Wightman
variable {I : Type} [Fintype I] {p : I → Words L} {c : I → ℂ}
def matrix (W : Functionals L) (p : I → Words L) (c : I → ℂ) (l r : Words L) :=
  ∑ i, c i * W.W (l ++ p i ++ r)

def squareTest (W : Functionals L) (p : I → Words L) (c : I → ℂ) :=
  ∑ i, conj (c i) * matrix W p c (dagger W.A (p i)) []

def vector (V : Cyclic W.kernel E) (p : I → Words L) (c : I → ℂ) :=
  ∑ i, c i • V.ket (p i)

def bra (V : Cyclic W.kernel E) (p : I → Words L) (c : I → ℂ) (l : Words L) :=
  ∑ i, conj (c i) • V.ket (dagger W.A (l ++ p i))

variable (V)

omit [CompleteSpace E] in
lemma at_vacuum (p : I → Words L) (c : I → ℂ) (l : Words L) :
    matrix W p c l [] = ⟪V.ket (dagger W.A l),vector V p c⟫_ℂ := by
  simp only [matrix,vector,inner_sum,inner_smul_right,V.gram,Functionals.kernel,
    dagger_twice,List.append_nil]

omit [CompleteSpace E] in
lemma at_word (p : I → Words L) (c : I → ℂ) (l r : Words L) :
    matrix W p c l r = ⟪bra V p c l,V.ket r⟫_ℂ := by
  simp only [matrix,bra,sum_inner,inner_smul_left,starRingEnd_self_apply,V.gram,
    Functionals.kernel,dagger_twice]

omit [CompleteSpace E] in
theorem square_iff : squareTest W p c = 0 ↔ vector V p c = 0 := by
  have he : squareTest W p c = ⟪vector V p c,vector V p c⟫_ℂ := by
    simp only [squareTest,at_vacuum V,dagger_twice]
    conv_rhs => lhs; rw [vector]
    rw [sum_inner]
    simp only [inner_smul_left]
  rw [he,inner_self_eq_zero]

variable {V}

theorem Spectrum.separating (s : Spectrum M V) (hl : W.Local) (hp : ∀ i, Compact (p i))
    (h : vector V p c = 0) (l r : Words L) : matrix W p c l r = 0 := by
  obtain ⟨U,hu,h₀,he⟩ := common_exterior hl hp
  have hb : bra V p c l = 0 := by
    apply s.separates hu h₀
    intro q hq
    rw [← at_word]
    have hh : matrix W p c l q = matrix W p c (l ++ q) [] := by
      simp only [matrix,he q hq,List.append_nil]
    rw [hh,at_vacuum V,h,inner_zero_right]
  rw [at_word V,hb,inner_zero_left]

theorem Spectrum.square_test (s : Spectrum M V) (hl : W.Local) (hp : ∀ i, Compact (p i)) :
    squareTest W p c = 0 ↔ ∀ l r, matrix W p c l r = 0 := by
  constructor
  · exact fun h => s.separating hl hp ((square_iff V).mp h)
  · intro h
    simp [squareTest,h]

theorem spec {R : Labels L} (h : W.Covariant R)
    (hs : ∀ p, SpectralZero (W.coefficient p p) futureSetᶜ) :
    Spectrum (W.space.vectors.motion h) W.space.vectors :=
  ⟨W.space.vectors.translate h,hs⟩

theorem verification {R : Labels L} (h : W.Covariant R) (hl : W.Local)
    (hs : ∀ p, SpectralZero (W.coefficient p p) futureSetᶜ) (hp : ∀ i, Compact (p i)) :
    squareTest W p c = 0 ↔ ∀ l r, matrix W p c l r = 0 :=
  (spec h hs).square_test hl hp

end TensorWightman.QFT.Reeh
end
end

section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Reeh
open Profile Last Last.Bochner
open Reconstruction Cluster ChargeBoundary
open Corr (SpaceTest)
variable {f g : SpaceTest} {U : Set H4} {r : ℝ}
def freq (p : H4) := ((2*Real.pi)⁻¹ : ℝ) • p

def response (p : H4) : SpaceTest →L[ℂ] ℂ :=
  (TensorWightman.pointEvaluation (freq p)).comp Bochner.transform.symm.toContinuousLinearMap

lemma mode_freq (x p : H4) : mode x (freq p) = wave x p := by
  simp only [freq,mode,real_inner_smul_right,← mul_assoc,
    mul_inv_cancel₀ (show 2*Real.pi ≠ 0 by positivity),one_mul,real_inner_comm x p,Last.wave]

lemma response_apply (p : H4) (f : SpaceTest) :
    response p f = ∫ x, f x * wave x p := by
  change Bochner.transform.symm f (freq p) = _
  rw [Bochner.inverse,ContinuousLinearEquiv.apply_symm_apply]
  apply integral_congr_ae
  filter_upwards with x
  rw [mode_freq,mul_comm]

lemma response_continuous (f : SpaceTest) : Continuous (fun p => response p f) :=
  (Bochner.transform.symm f).continuous.comp (show Continuous freq by unfold freq; fun_prop)

lemma response_bound (p : H4) (f : SpaceTest) : ‖response p f‖ ≤ ∫ x, ‖f x‖ := by
  rw [response_apply]
  apply norm_integral_le_of_norm_le (f.integrable.norm)
  filter_upwards with x
  rw [norm_mul,wave_norm,mul_one]

lemma response_shift (p y : H4) (f : SpaceTest) :
    response p (shiftTest y f) = wave y p * response p f := by
  rw [response_apply,response_apply,← integral_add_left_eq_self _ y,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [shift_value,add_sub_cancel_left,wave_add,mul_left_comm]

theorem response_convolution (p : H4) (f g : SpaceTest) :
    response p (convolution f g) = response p f * response p g := by
  rw [convolution_apply,response_apply p f,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  rw [response_shift,mul_assoc]

lemma response_center (p : H4) :
    Tendsto (fun n => response p (center n)) atTop (𝓝 1) := by
  have he := centered_limit (wave_continuous.comp
    ((continuous_id (X := H4)).prodMk (continuous_const (y := p))))
  simpa only [comp_apply,wave_zero,response_apply,id_eq] using! he

lemma center_even (n : ℕ) (x : H4) : center n (-x) = center n x :=
  congrArg Complex.ofReal ((localBump n).normed_neg (μ := volume) x)

lemma center_real_wave (p : H4) (n : ℕ) : (response p (center n)).im = 0 := by
  have he : conj (response p (center n)) = response p (center n) := by
    rw [response_apply,← integral_conj,← integral_neg_eq_self (fun x => center n x * wave x p)]
    simp only [center_even,map_mul,wave_star,Complex.conj_eq_iff_im.mpr (center_real _ _)]
  exact Complex.conj_eq_iff_im.mp he

end TensorWightman.QFT.Reeh
end
end

section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Reeh
open Profile Last Last.Bochner
open Reconstruction Cluster ChargeBoundary
open Corr (SpaceTest)
variable {f g : SpaceTest} {U : Set H4} {r : ℝ}
open Tests

def box (n : ℕ) := Finset.range (n+1) ×ˢ Finset.range (n+1)

def factor (g : ℕ → SpaceTest) (n : ℕ) :=
  ((1:ℝ)/2)^n / (1 + cap (box n) (g n))

lemma factor_pos (g : ℕ → SpaceTest) (n : ℕ) : 0 < factor g n := by
  unfold factor
  positivity

def term (g : ℕ → SpaceTest) (n : ℕ) := (factor g n : ℂ) • g n

lemma term_le (g : ℕ → SpaceTest) {n : ℕ} {s : Orders} (hn : degree s ≤ n) :
    cap s (term g n) ≤ ((1:ℝ)/2)^n := by
  have hs : s ⊆ box n := by
    intro i hi
    have ht : i.1 + 1 + i.2 ≤ degree s := Finset.le_sup (f := fun i => i.1+1+i.2) hi
    simp only [box,Finset.mem_product,Finset.mem_range]
    omega
  apply (Tests.mono hs _).trans
  rw [term,map_smul_eq_mul,Complex.norm_real,Real.norm_of_nonneg (factor_pos g n).le,
    factor,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

lemma cap_sum (s : Orders) (f : ℕ → SpaceTest) (t : Finset ℕ) :
    cap s (∑ n ∈ t, f n) ≤ ∑ n ∈ t, cap s (f n) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (map_add_le_add _ _ _).trans (add_le_add le_rfl ih)

theorem term_summable (g : ℕ → SpaceTest) : Summable (term g) := by
  let : CompleteSpace SpaceTest := Schwartz.complete
  apply summable_iff_vanishing.mpr
  intro U hU
  obtain ⟨⟨s,a⟩,ha,hs⟩ := (schwartz_withSeminorms ℂ H4 ℂ).hasBasis_zero_ball.mem_iff.mp hU
  change 0 < a at ha
  have hh := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  obtain ⟨t,ht⟩ := summable_iff_vanishing_norm.mp hh _ ha
  refine ⟨t ∪ Finset.range (degree s),fun u hu => hs (Seminorm.mem_ball_zero _ |>.mpr ?_)⟩
  obtain ⟨h₁,h₂⟩ := Finset.disjoint_union_right.mp hu
  apply (cap_sum s _ u).trans_lt
  refine lt_of_le_of_lt (Finset.sum_le_sum (g := fun n => ((1:ℝ)/2)^n) ?_)
    ((le_abs_self _).trans_lt (ht u h₁))
  intro n hn
  exact term_le g (not_lt.mp (fun h => Finset.disjoint_left.mp h₂ hn (Finset.mem_range.mpr h)))

def series (g : ℕ → SpaceTest) := ∑' n, term g n

lemma series_apply (D : SpaceTest →L[ℂ] ℂ) (g : ℕ → SpaceTest) :
    D (series g) = ∑' n, (factor g n : ℂ) * D (g n) := by
  rw [series,D.map_tsum (term_summable g)]
  simp only [term,_root_.map_smul,smul_eq_mul]

lemma series_positive (D : SpaceTest →L[ℂ] ℂ) (g : ℕ → SpaceTest)
    (h : ∀ n, 0 ≤ (D (g n)).re) (hp : ∃ n, 0 < (D (g n)).re) :
    0 < (D (series g)).re := by
  have hs : Summable (fun n => D (term g n)) := D.summable (term_summable g)
  have he (n : ℕ) : (D (term g n)).re = factor g n * (D (g n)).re := by
    simp [term]
  obtain ⟨n,hn⟩ := hp
  rw [series,D.map_tsum (term_summable g),Complex.re_tsum hs]
  have hn' : 0 < (D (term g n)).re := by rw [he]; exact mul_pos (factor_pos _ _) hn
  apply hn'.trans_le
  apply (Complex.reCLM.summable hs).le_tsum n
  intro k _
  change 0 ≤ (D (term g k)).re
  rw [he]
  exact mul_nonneg (factor_pos _ _).le (h k)

lemma series_real (D : SpaceTest →L[ℂ] ℂ) (g : ℕ → SpaceTest)
    (h : ∀ n, (D (g n)).im = 0) : (D (series g)).im = 0 := by
  have hs : Summable (fun n => D (term g n)) := D.summable (term_summable g)
  rw [series,D.map_tsum (term_summable g),Complex.im_tsum hs]
  simp [term,h]

lemma series_nonneg (D : SpaceTest →L[ℂ] ℂ) (g : ℕ → SpaceTest)
    (h : ∀ n, 0 ≤ (D (g n)).re) : 0 ≤ (D (series g)).re := by
  have hs : Summable (fun n => D (term g n)) := D.summable (term_summable g)
  rw [series,D.map_tsum (term_summable g),Complex.re_tsum hs]
  apply tsum_nonneg
  intro n
  simpa [term] using! mul_nonneg (factor_pos g n).le (h n)

end TensorWightman.QFT.Reeh
end
end

section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Reeh
open Profile Last Last.Bochner
open Reconstruction Cluster ChargeBoundary
open Corr (SpaceTest)
variable {f g : SpaceTest} {U : Set H4} {r : ℝ}
open Metric

def piece (n : ℕ) := convolution (center n) (center n)

lemma convolution_value (f g : SpaceTest) (x : H4) :
    convolution f g x = ∫ y, f y * g (x-y) := by
  have he := convolution_apply (TensorWightman.pointEvaluation x) f g
  simpa only [TensorWightman.pointEvaluation_apply,shift_value] using! he

lemma piece_real (n : ℕ) (x : H4) : (piece n x).im = 0 ∧ 0 ≤ (piece n x).re := by
  have he : piece n x = ((∫ y, (localBump n).normed volume y *
      (localBump n).normed volume (x-y) : ℝ) : ℂ) := by
    rw [piece,convolution_value]
    refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (μ := volume)
      (f := fun y => (localBump n).normed volume y * (localBump n).normed volume (x-y)))
    apply integral_congr_ae
    filter_upwards with y
    exact (Complex.ofReal_mul ((localBump n).normed volume y)
      ((localBump n).normed volume (x-y))).symm
  rw [he,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨rfl,integral_nonneg (fun y => mul_nonneg ((localBump n).nonneg_normed _)
    ((localBump n).nonneg_normed _))⟩

lemma piece_wave (n : ℕ) (p : H4) :
    (response p (piece n)).im = 0 ∧ 0 ≤ (response p (piece n)).re := by
  rw [piece,response_convolution]
  simp only [Complex.mul_re,Complex.mul_im,center_real_wave,zero_mul,mul_zero,sub_zero,add_zero]
  exact ⟨trivial,mul_self_nonneg _⟩

lemma piece_limit (p : H4) : Tendsto (fun n => (response p (piece n)).re) atTop (𝓝 1) := by
  have ht := (response_center p).mul (response_center p)
  rw [one_mul] at ht
  simp only [piece,response_convolution]
  exact Complex.continuous_re.continuousAt.tendsto.comp ht

lemma piece_support (hr : 0 < r) : ∀ᶠ n in atTop, tsupport (piece n) ⊆ closedBall (0:H4) r := by
  filter_upwards [center_small (ball_mem_nhds (0:H4) (half_pos hr))] with n hn
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  by_contra h
  apply hx
  rw [piece,convolution_value]
  apply integral_eq_zero_of_ae
  filter_upwards with y
  rw [Pi.zero_apply,mul_eq_zero]
  by_contra! hz
  have hy := hn (subset_tsupport (center n) hz.1)
  have hu := hn (subset_tsupport (center n) hz.2)
  rw [mem_ball,dist_zero_right] at hy hu
  rw [mem_closedBall,dist_zero_right] at h
  exact h ((norm_le_insert' _ y).trans ((add_le_add hy.le hu.le).trans_eq (add_halves _)))

end TensorWightman.QFT.Reeh
end
end

section
/-! One real compact smooth test has strictly positive Fourier
response everywhere. Its support can be made arbitrarily small.
The construction is independent of all fields and their spectrum. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Reeh
open Profile Last Last.Bochner
open Reconstruction Cluster ChargeBoundary
open Corr (SpaceTest)
variable {f g : SpaceTest} {U : Set H4} {r : ℝ}
open Metric

def combined (N : ℕ) := series (fun n => piece (N+n))

theorem combined_inside (hU : U ∈ 𝓝 (0:H4)) : ∃ N, Inside U (combined N) := by
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp hU
  obtain ⟨N,hN⟩ := eventually_atTop.1 (piece_support hr)
  have he : tsupport (combined N) ⊆ closedBall (0:H4) r := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    by_contra ha
    apply hx
    let D := TensorWightman.pointEvaluation x
    have hz (n : ℕ) : D (piece (N+n)) = 0 := by
      change piece (N+n) x = 0
      exact image_eq_zero_of_notMem_tsupport (fun hw => ha (hN (N+n) (Nat.le_add_right N n) hw))
    change D (series (fun n => piece (N+n))) = 0
    simp only [series_apply,hz,mul_zero,tsum_zero]
  exact ⟨N,(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure he,he.trans h⟩

lemma combined_real (N : ℕ) (x : H4) :
    (combined N x).im = 0 ∧ 0 ≤ (combined N x).re := by
  let D := TensorWightman.pointEvaluation x
  let g := fun n => piece (N+n)
  exact ⟨series_real D g (fun n => (piece_real _ _).1),
    series_nonneg D g (fun n => (piece_real _ _).2)⟩

theorem combined_response (N : ℕ) (p : H4) :
    (response p (combined N)).im = 0 ∧ 0 < (response p (combined N)).re := by
  let g := fun n => piece (N+n)
  refine ⟨series_real _ g (fun n => (piece_wave _ _).1),
    series_positive _ g (fun n => (piece_wave _ _).2) ?_⟩
  obtain ⟨m,hm,ht⟩ := ((eventually_ge_atTop N).and
    ((piece_limit p).eventually (lt_mem_nhds zero_lt_one))).exists
  exact ⟨m-N,by simpa only [g,Nat.add_sub_of_le hm] using! ht⟩

structure WaveTest (U : Set H4) (f : SpaceTest) : Prop where
  inside : Inside U f
  real : ∀ x, (f x).im = 0
  nonneg : ∀ x, 0 ≤ (f x).re
  unit : (∫ x, f x) = 1
  evenResponse : ∀ p, (response p f).im = 0
  positive : ∀ p, 0 < (response p f).re

lemma wave_integral (f : SpaceTest) : response 0 f = ∫ x, f x := by
  simp [response_apply,Last.wave]

theorem wave_test (hU : U ∈ 𝓝 (0:H4)) : ∃ f, WaveTest U f := by
  obtain ⟨N,hN⟩ := combined_inside hU
  let g := combined N
  let m := (response 0 g).re
  have hm : 0 < m := (combined_response N 0).2
  have hp : 0 < m⁻¹ := inv_pos.mpr hm
  let f := (↑(m⁻¹) : ℂ) • g
  have hs : tsupport f ⊆ tsupport g := by
    apply closure_mono
    intro x hx
    exact fun he => hx (by simp [f,he])
  refine ⟨f,⟨hN.1.of_isClosed_subset isClosed_closure hs,hs.trans hN.2⟩,?_,?_,?_,?_,?_⟩
  · intro x
    simp [f,g,(combined_real N x).1]
  · intro x
    simpa [f,g] using! mul_nonneg hp.le (combined_real N x).2
  · have he : response 0 g = (m : ℂ) :=
      Complex.ext rfl (combined_response N 0).1
    rw [← wave_integral]
    change response 0 ((↑(m⁻¹):ℂ) • g) = _
    rw [_root_.map_smul,smul_eq_mul,he,← Complex.ofReal_mul,inv_mul_cancel₀ hm.ne',
      Complex.ofReal_one]
  · intro p
    simp [f,g,(combined_response N p).1]
  · intro p
    simpa [f,g] using! mul_pos hp (combined_response N p).2

end TensorWightman.QFT.Reeh
end
end

section
/-! A positive spectral multiplier detects the zero vector, also
when the support of the spectral measure is unbounded. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Reeh
open Profile Last Last.Bochner
open Reconstruction
open Corr (SpaceTest)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {M : Motion E} {V : Cyclic W.kernel E}
open Cluster
variable {p : Words L} {f g : SpaceTest} {U : Set H4} {u v : E}
    {μ : Measure H4}
variable [IsFiniteMeasure μ]

omit [CompleteSpace E] in
lemma integrate_response (h : Law M v μ) (f : SpaceTest) :
    (∫ p, response p f ∂μ) = (∫ x, f x * ⟪v,M.shift x v⟫_ℂ) := by
  let A := fun x p => f x * wave x p
  have hi : Integrable (uncurry A) (volume.prod μ) := by
    apply (f.integrable.norm.mul_prod (integrable_const (1:ℝ))).mono'
    · exact ((f.continuous.comp continuous_fst).mul wave_continuous).aestronglyMeasurable
    · filter_upwards with q
      change ‖f q.1 * wave q.1 q.2‖ ≤ ‖f q.1‖ * 1
      rw [norm_mul,wave_norm]
  simp only [response_apply,← h _,charFun,← integral_const_mul]
  exact (integral_integral_swap hi).symm

omit [CompleteSpace E] in
theorem WaveTest.detect (hf : WaveTest U f) (h : Law M v μ)
    (hz : (∫ x, f x * ⟪v,M.shift x v⟫_ℂ) = 0) : v = 0 := by
  have he := (integrate_response h f).trans hz
  have hi : Integrable (fun p => response p f) μ :=
    (integrable_const _).mono' (response_continuous f).aestronglyMeasurable
      (Eventually.of_forall fun p => response_bound p f)
  have h₀ : (∫ p, (response p f).re ∂μ) = 0 := by
    refine (integral_re hi).trans ?_
    rw [he]
    rfl
  have hn : 0 ≤ (fun p => (response p f).re) := fun p => (hf.positive p).le
  have ha := (integral_eq_zero_iff_of_nonneg hn hi.re).mp h₀
  have hu : μ univ = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ha] with p hp
    exact fun _ => (hf.positive p).ne' hp
  have hd := h 0
  rw [M.shift_zero] at hd
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [← hd,charFun,Measure.measure_univ_eq_zero.mp hu,integral_zero_measure]

omit [CompleteSpace E] in
theorem WaveTest.convolution_zero (hf : WaveTest U f)
    (A : SpaceTest →L[ℂ] E) (h : Law M (A g) μ) (hz : A f = 0)
    (hm : ∀ x ∈ tsupport g, A (shiftTest x f) = M.shift x (A f))
    (hk : ∀ x ∈ tsupport f, A (shiftTest x g) = M.shift x (A g)) : A g = 0 := by
  let D := (innerSL ℂ (A g)).comp A
  have hd (p : SpaceTest) : D p = ⟪A g,A p⟫_ℂ := rfl
  apply hf.detect h
  calc
    _ = D (convolution f g) := by
      rw [convolution_apply]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ tsupport f
      · rw [hd,hk _ hx]
      simp only [image_eq_zero_of_notMem_tsupport hx,zero_mul]
    _ = 0 := by
      rw [convolution_swap,convolution_apply]
      apply integral_eq_zero_of_ae
      filter_upwards with x
      rw [Pi.zero_apply]
      by_cases hx : x ∈ tsupport g
      · rw [hd,hm _ hx,hz,map_zero,inner_zero_right,mul_zero]
      rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]

end TensorWightman.QFT.Reeh
end
end

section
/-! One wave test suffices for an operator-valued distribution that
is covariant on a neighborhood. Only its action on the vacuum is needed. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Reeh
open Profile Last Last.Bochner
open Reconstruction
open Corr (SpaceTest)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {M : Motion E} {V : Cyclic W.kernel E}
open Cluster
variable {U : Set H4} {u : E} {l r : Words L} {G : Set L} {N : ℕ}
open Wightman
variable {I : Type} [Fintype I] {p : I → Words L} {c : I → ℂ}
open Flux (Ix)
variable {R : Labels L} {f g : SpaceTest} {T : Ix → Ix → L} {B : L}
def Slides (M : Motion E) (U : Set H4) (A : SpaceTest →L[ℂ] E) :=
  ∀ g, Inside U g → ∀ x ∈ U, A (shiftTest x g) = M.shift x (A g)

variable (s : WordSystem M V) (hf : WaveTest U f)
include s hf

theorem one_local (A : SpaceTest →L[ℂ] E) (h : Slides M U A)
    (hz : A f = 0) (hg : Inside U g) : A g = 0 :=
  hf.convolution_zero A (s.regular _).bochner hz
    (fun x hx => h _ hf.inside x (hg.2 hx)) (fun x hx => h _ hg x (hf.inside.2 hx))

theorem one_global (A : SpaceTest →L[ℂ] E)
    (h : ∀ x g, A (shiftTest x g) = M.shift x (A g))
    (hz : A f = 0) (g : SpaceTest) : A g = 0 :=
  hf.convolution_zero A (s.regular _).bochner hz (fun x _ => h x _) (fun x _ => h x _)

omit s hf in
lemma compact_partial (i : Ix) (hg : HasCompactSupport ⇑g) :
    HasCompactSupport ⇑(partialLast i g) := hg.fderiv_apply (𝕜 := ℝ) _

omit s hf in
lemma shift_partial (i : Ix) (x : H4) (g : SpaceTest) :
    partialLast i (shiftTest x g) = shiftTest x (partialLast i g) := by
  apply SchwartzMap.ext
  intro y
  rw [shift_value]
  have he : ⇑(shiftTest x g) = ⇑g ∘ (fun z => id z-x) := funext (shift_value x g)
  change fderiv ℝ (shiftTest x g) y (Last.pos (Null.U i)) =
    fderiv ℝ g (y-x) (Last.pos (Null.U i))
  rw [he,((g.differentiableAt (x := y-x)).hasFDerivAt.comp y
    ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x)).fderiv]
  rfl

omit s hf in
lemma shift_negative (x : H4) (g : SpaceTest) : shiftTest x (-g) = -shiftTest x g := by
  apply SchwartzMap.ext
  intro y
  rw [shift_value]
  change -(g (y-x)) = -(shiftTest x g y)
  rw [shift_value]

end TensorWightman.QFT.Reeh
end
end
