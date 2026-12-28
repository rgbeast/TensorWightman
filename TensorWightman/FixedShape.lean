module

public import TensorWightman.KinematicLocal
public import TensorWightman.Schwinger

/-!
# A single test shape suffices in local cyclicity

With a test of nowhere zero Fourier response, independent translations
in any nonempty open window suffice at every letter of a word. The
translation parameters can be restricted to a dense sequence.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate ContDiff
open TensorWightman TensorWightman.QFT
open TensorWightman.QFT.Corr (SpaceTest)
open TensorWightman.QFT.Last TensorWightman.QFT.Reconstruction
open Profile Reeh Cluster

namespace TensorWightman.QFT.FixedShape
variable {f : SpaceTest} {U X : Set H4}

lemma responses (x : H4) : ∃ p, freq p = x :=
  ⟨(2*Real.pi) • x, inv_smul_smul₀ (by positivity : 2 * Real.pi ≠ 0) x⟩

lemma factor (hf : ∀ p, response p f ≠ 0) (k : SpaceTest) (hk : HasCompactSupport ⇑k) :
    ∃ g, Bochner.transform k = convolution g f := by
  let b := Bochner.transform.symm f
  have hn (x : H4) : b x ≠ 0 := by
    obtain ⟨p,rfl⟩ := responses x
    exact hf p
  let u := fun x => k x / b x
  have hd : ContDiff ℝ ∞ u := by
    simp only [u,div_eq_mul_inv]
    exact (k.smooth ⊤).mul ((b.smooth ⊤).inv hn)
  have hc : HasCompactSupport u := by
    simp only [u,div_eq_mul_inv]
    exact hk.mul_right
  let g : SpaceTest := hc.toSchwartzMap hd
  refine ⟨Bochner.transform g, Bochner.transform.symm.injective ?_⟩
  ext x
  obtain ⟨p,rfl⟩ := responses x
  change response p (Bochner.transform k) = response p _
  rw [response_convolution]
  change Bochner.transform.symm _ (freq p) =
    Bochner.transform.symm (Bochner.transform g) (freq p) * b (freq p)
  rw [ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]
  exact (div_mul_cancel₀ _ (hn _)).symm

def shifts (f : SpaceTest) (X : Set H4) := (fun x => shiftTest x f) '' X

theorem determine (hf : ∀ p, response p f ≠ 0) :
    Determines (shifts f univ) := by
  intro D h v
  let E := D.comp Bochner.transform.toContinuousLinearMap
  have hz (k : SpaceTest) (hk : HasCompactSupport ⇑k) : E k = 0 := by
    obtain ⟨g,he⟩ := factor hf k hk
    change D (Bochner.transform k) = _
    rw [he,convolution_apply]
    apply integral_eq_zero_of_ae
    filter_upwards with x
    rw [h _ ⟨x,mem_univ _,rfl⟩,mul_zero]
    rfl
  let k := Bochner.transform.symm v
  have h0 : E k = 0 :=
    tendsto_nhds_unique (E.continuous.continuousAt.tendsto.comp (Wightman.FieldsOn.truncate_limit k))
      (tendsto_const_nhds.congr' (Eventually.of_forall
        fun r => (hz _ (Carriers.compact k r)).symm))
  change D (Bochner.transform (Bochner.transform.symm v)) = 0 at h0
  rwa [ContinuousLinearEquiv.apply_symm_apply] at h0

open JointVacuum
variable {L : Type} {G : Set L} {c : Words L → ℂ} {n : ℕ}

/-- Positive energy is only needed through propagation of zeros. This
works with a general Hilbert coefficient and with a difference of two
vacuum distributions in different Hilbert spaces. -/
structure Rules (c : Words L → ℂ) : Prop where
  slot : ∀ l r i, ∃ F : SpaceTest →L[ℂ] ℂ, ∀ g, c (l ++ (i,g)::r) = F g
  translate : ∀ l r {x : H4},
    (∀ᶠ y in 𝓝 x, c (l ++ shiftWord y r) = 0) → ∀ z, c (l ++ shiftWord z r) = 0

theorem of_suffix (hb : SuffixBoundary c) : Rules c :=
  ⟨hb.slot,fun l r _ => hb.translate l r⟩

theorem Rules.letter (h : Rules c) (l : Words L) (j : L) (i : Fin n → L)
    {D : Set H4} (hd : Dense D) (hu : IsOpen X) (hne : X.Nonempty)
    (hf : ∀ p, response p f ≠ 0)
    (hz : ∀ a ∈ shifts f (X ∩ D), ∀ q : Fin n → SpaceTest, c (l ++ (j,a)::wordAt i q) = 0)
    (g : SpaceTest) (q : Fin n → SpaceTest) :
    c (l ++ (j,g)::wordAt i q) = 0 := by
  have hv (a : H4) (ha : a ∈ X) (t : Fin n → SpaceTest) :
      c (l ++ (j,shiftTest a f)::wordAt i t) = 0 := by
    obtain ⟨F,hF⟩ := h.slot l (wordAt i t) j
    have he : EqOn (fun y => F (shiftTest y f)) (fun _ => 0) (X ∩ D) := by
      intro y hy
      exact (hF _).symm.trans (hz _ ⟨y,hy,rfl⟩ t)
    rw [hF]
    exact he.closure (F.continuous.comp (shift_continuous f)) continuous_const
      (hu.inter_closure ⟨ha,hd a⟩)
  obtain ⟨F,hF⟩ := h.slot l (wordAt i q) j
  rw [hF]
  apply determine hf F _ g
  rintro _ ⟨z,_,rfl⟩
  rw [← hF]
  let p := (j,f)::shiftWord (-z) (wordAt i q)
  obtain ⟨x,hx⟩ := hne
  have he : ∀ᶠ y in 𝓝 x, c (l ++ shiftWord y p) = 0 := by
    filter_upwards [hu.mem_nhds hx] with y hy
    rw [show p = (j,f)::shiftWord (-z) (wordAt i q) from rfl,shift_cons,← word_add,shift_wordAt]
    exact hv y hy _
  have ht := h.translate l p he z
  rw [show p = (j,f)::shiftWord (-z) (wordAt i q) from rfl,shift_cons,← word_add,add_neg_cancel,word_zero] at ht
  exact ht

theorem Rules.windows (h : Rules c) (l : Words L) (i : Fin n → L)
    (V Z : Fin n → Set H4) (b : Fin n → SpaceTest)
    (hd : ∀ k, Dense (Z k)) (hu : ∀ k, IsOpen (V k)) (hne : ∀ k, (V k).Nonempty)
    (hf : ∀ k p, response p (b k) ≠ 0)
    (hz : ∀ q : Fin n → SpaceTest, (∀ k, q k ∈ shifts (b k) (V k ∩ Z k)) →
      c (l ++ wordAt i q) = 0)
    (q : Fin n → SpaceTest) : c (l ++ wordAt i q) = 0 := by
  induction n generalizing l with
  | zero => exact hz q (fun k => Fin.elim0 k)
  | succ n ih =>
    rw [wordAt_succ]
    apply h.letter l (i 0) (Fin.tail i) (hd 0) (hu 0) (hne 0) (hf 0)
    intro g hg r
    have he (u : Fin n → SpaceTest) (hh : ∀ k, u k ∈ shifts (Fin.tail b k)
        (Fin.tail V k ∩ Fin.tail Z k)) :
        c (l ++ [(i 0,g)] ++ wordAt (Fin.tail i) u) = 0 := by
      have hp : ∀ k, (Fin.cons g u : Fin (n+1) → SpaceTest) k ∈ shifts (b k) (V k ∩ Z k) := by
        intro k
        cases k using Fin.cases with
        | zero => exact hg
        | succ k => exact hh k
      have ht := hz (Fin.cons g u) hp
      rw [wordAt_succ,Fin.cons_zero,Fin.tail_cons] at ht
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using! ht
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using!
      ih (l ++ [(i 0,g)]) (Fin.tail i) (Fin.tail V) (Fin.tail Z) (Fin.tail b)
        (fun k => hd k.succ) (fun k => hu k.succ) (fun k => hne k.succ)
        (fun k => hf k.succ) he r

variable {D : Set H4}

theorem compare {T S : JointTest n →L[ℂ] ℂ} (h : HasSuffixBoundary T)
    (k : HasSuffixBoundary S) (V Z : Fin n → Set H4) (b : Fin n → SpaceTest)
    (hd : ∀ k, Dense (Z k)) (hu : ∀ k, IsOpen (V k)) (hne : ∀ k, (V k).Nonempty)
    (hf : ∀ k p, response p (b k) ≠ 0)
    (he : ∀ q : Fin n → SpaceTest, (∀ k, q k ∈ shifts (b k) (V k ∩ Z k)) →
      T (product q) = S (product q)) : T = S := by
  obtain ⟨L,c,i,hc,hi⟩ := h.sub k
  apply sub_eq_zero.mp
  apply product_ext
  intro q
  rw [← hi]
  apply (of_suffix hc).windows [] i V Z b hd hu hne hf
  intro r hr
  rw [List.nil_append,hi]
  exact sub_eq_zero.mpr (he r hr)

variable [AddCommGroup L] [Module ℂ L]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {W : Functionals L} {M : Motion E} {V : Cyclic W.kernel E}

theorem of_spectrum (s : Reeh.Spectrum M V) (u : E) :
    Rules (fun p => ⟪u,V.ket p⟫_ℂ) where
  slot l r i := ⟨(innerSL ℂ u).comp (vectorSlot V l r i),fun _ => rfl⟩
  translate l r _ := s.unique u l r

theorem total (s : Reeh.Spectrum M V) (hg : Submodule.span ℂ G = ⊤)
    (hd : Dense D) (hu : IsOpen X) (hne : X.Nonempty) (hf : ∀ p, response p f ≠ 0) :
    Last.Total (fun p : {p : Words L // Sample G (shifts f (X ∩ D)) p} => V.ket p.1) := by
  apply total_of_inner
  intro u hz
  apply V.total.test
  intro p
  rw [← inner_conj_symm]
  suffices ⟪u,V.ket p⟫_ℂ = 0 by rw [this,map_zero]
  apply (determine hf).words hg (vector_slots V (innerSL ℂ u)) _ p
  intro r hr
  let i := fun k => (r.get k).1
  have he : ∀ t : Fin r.length → SpaceTest, (∀ k, t k ∈ shifts f (X ∩ D)) →
      ⟪u,V.ket ([] ++ wordAt i t)⟫_ℂ = 0 := by
    intro t ht
    apply hz ⟨wordAt i t,?_⟩
    intro a ha
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp ha
    exact ⟨(hr _ (r.get_mem k)).1,ht k⟩
  have hh := (of_spectrum s u).windows [] i (fun _ => X) (fun _ => D) (fun _ => f)
    (fun _ => hd) (fun _ => hu) (fun _ => hne) (fun _ => hf) he (fun k => (r.get k).2)
  rw [List.nil_append,show wordAt i (fun k => (r.get k).2) = r from word_get r] at hh
  exact hh

open Metric

theorem local_fit (hu : IsOpen U) (hne : U.Nonempty) :
    ∃ (r : ℝ) (b : SpaceTest) (Y : Set H4), 0 < r ∧ WaveTest (ball 0 r) b ∧
      IsOpen Y ∧ Y.Nonempty ∧ ∀ x ∈ Y, Inside U (shiftTest x b) := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨d,hd,hs⟩ := isOpen_iff.mp hu x hx
  have hr := half_pos hd
  obtain ⟨b,hb⟩ := wave_test (ball_mem_nhds (0 : H4) hr)
  refine ⟨d/2,b,ball x (d/2),hr,hb,isOpen_ball,nonempty_ball.mpr hr,?_⟩
  intro z hz
  refine ⟨shift_compact _ hb.inside.1,fun w hw => hs ?_⟩
  have hh : dist w z < d/2 := by
    rw [dist_eq_norm]
    simpa only [mem_ball,dist_zero_right] using! hb.inside.2 (shift_support _ _ hw)
  exact (dist_triangle w z x).trans_lt ((add_lt_add hh (mem_ball.mp hz)).trans_eq (add_halves _))

theorem local_family (hu : IsOpen U) (hne : U.Nonempty)
    (hd : Dense D) (hc : D.Countable) :
    ∃ (r : ℝ) (b : SpaceTest) (Y : Set H4), 0 < r ∧ WaveTest (ball 0 r) b ∧
      IsOpen Y ∧ Y.Nonempty ∧ (shifts b (Y ∩ D)).Countable ∧
      (∀ g ∈ shifts b (Y ∩ D), Inside U g) ∧
      (∀ p : H4, response p b ≠ 0) ∧ (Y ∩ D).Nonempty := by
  obtain ⟨r,b,Y,hr,hb,hy,hn,hi⟩ := local_fit hu hne
  refine ⟨r,b,Y,hr,hb,hy,hn,(hc.mono inter_subset_right).image _,?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hi x hx.1
  · intro p he
    exact (hb.positive p).ne' (congrArg Complex.re he)
  · obtain ⟨x,hx⟩ := hn
    have hx' : x ∈ closure (Y ∩ D) := hy.inter_closure ⟨hx,hd x⟩
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty.mp he,closure_empty] at hx'
    exact hx'

theorem local_total (s : Reeh.Spectrum M V) (hg : Submodule.span ℂ G = ⊤)
    (hc : G.Countable) (hu : IsOpen U) (hne : U.Nonempty)
    (hd : Dense D) (hdc : D.Countable) :
    ∃ (r : ℝ) (b : SpaceTest) (Y : Set H4), 0 < r ∧ WaveTest (ball 0 r) b ∧
      IsOpen Y ∧ Y.Nonempty ∧ {p | Sample G (shifts b (Y ∩ D)) p}.Countable ∧
      (∀ p, Sample G (shifts b (Y ∩ D)) p → Localized U p) ∧
      Last.Total (fun p : {p : Words L // Sample G (shifts b (Y ∩ D)) p} => V.ket p.1) := by
  obtain ⟨r,b,Y,hr,hb,hy,hn,ht,hi,hf,_⟩ := local_family hu hne hd hdc
  exact ⟨r,b,Y,hr,hb,hy,hn,countable_words hc ht,fun _ hp a ha => hi _ (hp a ha).2,
    total s hg hd hy hn hf⟩

def products (n : ℕ) (f : SpaceTest) (X D : Set H4) :=
  (product (n := n)) '' {q | ∀ k, q k ∈ shifts f (X ∩ D)}

theorem product_countable (n : ℕ) (b : SpaceTest) (Y : Set H4) (hc : D.Countable) :
    (products n b Y D).Countable :=
  (Set.countable_pi (fun _ => (hc.mono inter_subset_right).image _)).image _

theorem fixed_arity (hu : IsOpen X) (hne : X.Nonempty)
    (hd : Dense D) (hf : ∀ p, response p f ≠ 0)
    {T S : JointTest n →L[ℂ] ℂ} (h : HasSuffixBoundary T) (k : HasSuffixBoundary S) :
    (∀ F ∈ products n f X D, T F = S F) ↔ T = S :=
  ⟨fun he => compare h k (fun _ => X) (fun _ => D) (fun _ => f)
    (fun _ => hd) (fun _ => hu) (fun _ => hne) (fun _ => hf)
    (fun q hq => he _ ⟨q,hq,rfl⟩),fun he _ _ => by rw [he]⟩

open ComponentData
open _root_.TensorWightman.QFT.Fields (Index)
variable {Tag : Type} {r : Tag → ℕ}

def Same (A B : Kernels r) (f : SpaceTest) (X D : Set H4) :=
  ∀ {m : ℕ} (i : Fin m → Index r), ∀ F ∈ products m f X D, A i F = B i F

theorem complete {A B : Kernels r} (h : Kinematics A) (k : Kinematics B)
    (hu : IsOpen X) (hne : X.Nonempty) (hd : Dense D) (hf : ∀ p, response p f ≠ 0) :
    Same A B f X D ↔ @A = @B := by
  constructor
  · intro he
    funext m i
    exact (fixed_arity hu hne hd hf (h.suffix i) (k.suffix i)).mp (he i)
  intro he
  subst B
  exact fun _ _ _ => rfl

theorem unitary {A B : OperatorTheory.System r}
    (hu : IsOpen X) (hne : X.Nonempty) (hd : Dense D) (hf : ∀ p, response p f ≠ 0) :
    (∀ {m : ℕ} (i : Fin m → Index r) (q : Fin m → SpaceTest),
      (∀ k, q k ∈ shifts f (X ∩ D)) → A.expectation (wordAt i q) = B.expectation (wordAt i q)) ↔
      ∃! T : A.E ≃ₗᵢ[ℂ] B.E, A.Intertwines B T := by
  rw [← OperatorTheory.System.equivalent,← complete A.axioms.kinematics B.axioms.kinematics hu hne hd hf]
  constructor
  · intro he m i F hF
    obtain ⟨q,hq,rfl⟩ := hF
    rw [← A.matches_kernels.products,← B.matches_kernels.products,he i q hq]
  · intro he m i q hq
    rw [A.matches_kernels.products,B.matches_kernels.products]
    exact he i _ ⟨q,hq,rfl⟩

/-- A vacuum simplicity test on the same sample vectors makes sense
before clustering. Average and escaping tests can vary word by word. -/
theorem simple (s : Reeh.Spectrum M V) (w : WordSystem M V)
    (hg : Submodule.span ℂ G = ⊤) (hd : Dense D)
    (hu : IsOpen X) (hne : X.Nonempty) (hf : ∀ p, response p f ≠ 0) :
    WordSystem.Simple M V ↔ ∀ p, Sample G (shifts f (X ∩ D)) p → Cluster.Test W p := by
  have hV (p : Words L) : ⟪V.vacuum.Ω,V.ket p⟫_ℂ = W.W p := V.gram [] p
  constructor
  · intro h p _
    apply (w.test_iff p).mpr
    rw [w.applied,vacuum_cut _ V.vacuum w.fixes h,V.vacuum.project,inner_smul_left,hV]
  · intro ha u hu'
    have he : w.P = V.vacuum.P := by
      apply sub_eq_zero.mp
      apply (total s hg hd hu hne hf).annihilates
      rintro ⟨p,hp⟩
      rw [sub_apply]
      apply sub_eq_zero.mpr
      apply w.only_if
      simp only [← inner_conj_symm _ V.vacuum.Ω,hV,(w.test_iff p).mp (ha p hp)]
    refine ⟨⟪V.vacuum.Ω,u⟫_ℂ,?_⟩
    rw [← V.vacuum.project,← he,w.projects_fixed u hu']

/-- At fixed kinematics, checking one diagonal cluster test per local
word suffices for the distributional vacuum axiom. -/
theorem clustering {A : Kernels r} (h : Kinematics A) (hd : Dense D)
    (hu : IsOpen X) (hne : X.Nonempty) (hf : ∀ p, response p f ≠ 0) :
    WightmanAxioms A ↔
      ∀ p, Sample (range (TensorLabels.component (r := r))) (shifts f (X ∩ D)) p →
        Cluster.Test h.data.distributions.words p := by
  let W := h.data.distributions.words
  let B := W.space.vectors
  have hs : Reeh.Spectrum (B.motion h.basic.covariant) B :=
    ⟨h.basic.system.translate,h.basic.forward⟩
  rw [← simple hs h.basic.system (TensorLabels.span r) hd hu hne hf,h.basic.system.some_iff]
  refine ((wightman_iff h.data).trans h.data.word_iff).trans ?_
  constructor
  · intro ha
    exact ha.cluster
  · intro hc
    exact ⟨h.basic.covariant,h.basic.locality,h.basic.forward,hc⟩

end TensorWightman.QFT.FixedShape
