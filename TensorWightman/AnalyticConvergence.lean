module

public import TensorWightman.AnalyticFinite

@[expose] public section

/-!
# Recovering a finite holomorphic hierarchy from convergent samples

The limiting analytic functions need not be specified. The conclusions
are intrinsic to the open tubes; representatives may differ elsewhere.
The bounds are local on the interior and need not control the boundary.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real

namespace TensorWightman.QFT.AnalyticData
open Profile Tube JointVacuum EuclideanStates NormalFamily
open Fields (Index)
open Lists (Cut)
open ComponentData (Balanced CoversOrders balanced_covers samplePoint sample_mem
  reflectionPhase reflectionPhase_ne)
open Forward (ComplexPoints afterFirst domain)

variable {Tag I : Type} {r : Tag → ℕ} {S : I → Family r} {F G : Family r} {L : Filter I}
    {V : Windows (Index r)} {d n m : ℕ} {R : ℕ → ℕ → Prop}

def InteriorBounds (S : I → Family r) (L : Filter I) (d : ℕ) : Prop :=
  ∀ {n : ℕ}, n ≤ d → ∀ i : Fin n → Index r,
    Bounds (fun a => S a i) L (domain (afterFirst n))

def InteriorLimit (S : I → Family r) (L : Filter I) (G : Family r) (d : ℕ) : Prop :=
  ∀ {n : ℕ}, n ≤ d → ∀ i : Fin n → Index r,
    TendstoLocallyUniformlyOn (fun a => S a i) (G i) L (domain (afterFirst n))

def SampleLimit (S : I → Family r) (L : Filter I) (G : Family r)
    (V : Windows (Index r)) (R : ℕ → ℕ → Prop) : Prop :=
  ∀ s t : Sample V, R s.1 t.1 → Tendsto (fun a => entry (S a) s t) L (𝓝 (entry G s t))

def SampleLimits (S : I → Family r) (L : Filter I)
    (V : Windows (Index r)) (R : ℕ → ℕ → Prop) : Prop :=
  ∀ s t : Sample V, R s.1 t.1 → ∃ z, Tendsto (fun a => entry (S a) s t) L (𝓝 z)

theorem InteriorLimit.bounds (h : InteriorLimit S L G d) (hg : HolomorphicThrough G d) :
    InteriorBounds S L d :=
  fun hn i => bounds_of_limit (Forward.domain_open _) (hg hn i).continuousOn (h hn i)

theorem InteriorLimit.sample (h : InteriorLimit S L G d) (V : Windows (Index r))
    (hr : ∀ n m, R n m → n + m ≤ d) : SampleLimit S L G V R :=
  fun s t hst => Tendsto.const_mul (reflectionPhase s.2.1 t.2.1)
    ((h (hr _ _ hst) ((Cut.atLength _ _).join s.2.1 t.2.1)).tendsto_at (sample_mem s t))

theorem SampleLimit.limits (h : SampleLimit S L G V R) : SampleLimits S L V R :=
  fun s t hr => ⟨_,h s t hr⟩

lemma SampleLimits.windows (h : SampleLimits S L V R) (hr : R n m)
    (i : Fin n → Index r) (j : Fin m → Index r) :
    ∀ z ∈ Forward.windows (Cut.atLength n m) (V i) (V j), ∃ w,
      Tendsto (fun a => S a ((Cut.atLength n m).join i j) z) L (𝓝 w) := by
  rintro _ ⟨q,p,rfl⟩
  obtain ⟨w,hw⟩ := h ⟨n,i,q⟩ ⟨m,j,p⟩ hr
  refine ⟨_,(hw.const_mul (reflectionPhase i j)⁻¹).congr' (Eventually.of_forall fun a => ?_)⟩
  exact inv_mul_cancel_left₀ (reflectionPhase_ne i j) _

variable [L.NeBot]

theorem SampleLimits.recover (h : SampleLimits S L V R) (hc : CoversOrders R d)
    (hd : ∀ a, HolomorphicThrough (S a) d) (hb : InteriorBounds S L d) :
    ∃ G : Family r, HolomorphicThrough G d ∧ InteriorLimit S L G d := by
  have e (l : ℕ) (hl : l ≤ d) (p : Fin l → Index r) : ∃ g,
      DifferentiableOn ℂ g (domain (afterFirst l)) ∧
        TendstoLocallyUniformlyOn (fun a => S a p) g L (domain (afterFirst l)) := by
    obtain ⟨n,m,rfl,hr⟩ := hc l hl
    let C := Cut.atLength n m
    obtain ⟨i,j,rfl⟩ := C.join_onto p
    exact (Forward.window_limit_iff C (V i) (V j) (fun a => hd a hl _)).mpr
      ⟨hb hl _,h.windows hr i j⟩
  choose! G hg using e
  exact ⟨fun {_} i => G _ i,fun hn i => (hg _ hn i).1,fun hn i => (hg _ hn i).2⟩

theorem balanced_limits_iff (hd : ∀ a, HolomorphicThrough (S a) d)
    (L : Filter I) [L.NeBot] (V : Windows (Index r)) :
    (∃ G : Family r, HolomorphicThrough G d ∧ InteriorLimit S L G d) ↔
    InteriorBounds S L d ∧ SampleLimits S L V (Balanced d) := by
  constructor
  · rintro ⟨G,hg,ht⟩
    exact ⟨InteriorLimit.bounds ht hg,SampleLimit.limits
      (InteriorLimit.sample ht V (fun _ _ h => h.1))⟩
  exact fun ⟨hb,he⟩ => he.recover (balanced_covers d) hd hb

theorem InteriorLimit.derivative (h : InteriorLimit S L G d)
    (hd : ∀ a, HolomorphicThrough (S a) d) (hn : n ≤ d) (i : Fin n → Index r) :
    TendstoLocallyUniformlyOn (fun a => fderiv ℂ (S a i)) (fderiv ℂ (G i)) L
      (domain (afterFirst n)) :=
  (derivative_limit (Forward.domain_open _) (fun a => hd a hn i) (h hn i)).2

theorem balanced_limit_iff (hd : ∀ a, HolomorphicThrough (S a) d)
    (hg : HolomorphicThrough G d) (V : Windows (Index r)) :
    InteriorLimit S L G d ↔ InteriorBounds S L d ∧ SampleLimit S L G V (Balanced d) := by
  constructor
  · exact fun h => ⟨InteriorLimit.bounds h hg,InteriorLimit.sample h V (fun _ _ hr => hr.1)⟩
  rintro ⟨hb,he⟩
  obtain ⟨B,hB,h⟩ := (balanced_limits_iff hd L V).mpr ⟨hb,he.limits⟩
  have hs : EqualSamples B G V (Balanced d) :=
    fun s t hr => tendsto_nhds_unique
      (InteriorLimit.sample h V (R := Balanced d) (fun _ _ hr => hr.1) s t hr) (he s t hr)
  intro n hn i
  exact (h hn i).congr_right ((balanced_iff hB hg V).mp hs hn i)

end TensorWightman.QFT.AnalyticData
