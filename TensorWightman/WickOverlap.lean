module

public import TensorWightman.Species
public import TensorWightman.WindowLimits

/-!
# Gluing tensor Wightman families from rational Wick data

The local subsystems need only cover all finite sets of species. Pairwise
agreement of the unphased component values may be tested on a different
nonempty window for every word and every pair of subsystems. Every mixed word
enters the consistency condition.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Function Topology
open TensorWightman TensorWightman.QFT
open TensorWightman.QFT.Reconstruction TensorWightman.QFT.JointVacuum
open TensorWightman.QFT.ComponentData
open TensorWightman.QFT.Fields (Index)
open TensorWightman.QFT.EuclideanStates
open TensorWightman.QFT.Species

namespace TensorWightman.QFT.WickOverlap

variable {S I : Type} {r : S → ℕ} {n : ℕ}

/-- The cover can consist of finite subsystems or larger ones. -/
def Covers (A : I → Set S) : Prop :=
  ∀ s : Finset S, ∃ a : I, (↑s : Set S) ⊆ A a

abbrev rank (r : S → ℕ) (s : Set S) := r ∘ (Subtype.val : s → S)

def Fits (i : Fin n → Index r) (s : Set S) := ∀ k, (i k).1 ∈ s

def liftWord (i : Fin n → Index r) {s : Set S} (h : Fits i s) : Fin n → Index (rank r s) :=
  fun k => ⟨⟨(i k).1,h k⟩,(i k).2⟩

theorem Covers.word {A : I → Set S} (ha : Covers A) (i : Fin n → Index r) :
    ∃ a, Fits i (A a) := by
  classical
  obtain ⟨a,hs⟩ := ha (Finset.univ.image fun k => (i k).1)
  exact ⟨a,fun k => hs (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩)⟩

/-- Rational sampling in a window after dividing by the nonzero Wick
phases of the ordered components. -/
def Agree (T U : JointTest n →L[ℂ] ℂ) : Prop :=
  ∃ V : Window n, ∀ q : RationalPoints n, embed q ∈ V.region →
    euclidean T (embed q) = euclidean U (embed q)

theorem Agree.eq {T U : JointTest n →L[ℂ] ℂ} (h : Agree T U)
    (ht : TailSupport T) (hu : TailSupport U) : T = U := by
  obtain ⟨V,he⟩ := h
  obtain ⟨x,hx⟩ := V.nonempty
  apply germ_injective ht hu (V.inside hx)
  filter_upwards [V.isOpen.eventually_mem hx] with y hy
  obtain ⟨q,hq⟩ := sample_sequence y
  have hT := (euclidean_analytic T y (V.inside hy)).continuousAt.tendsto.comp hq
  have hU := (euclidean_analytic U y (V.inside hy)).continuousAt.tendsto.comp hq
  refine tendsto_nhds_unique (hT.congr' ?_) hU
  filter_upwards [hq.eventually (V.isOpen.eventually_mem hy)] with j hj
  exact he (q j) hj

variable {A : I → Set S} {F : ∀ a, Kernels (rank r (A a))}

def Compatible (A : I → Set S) (F : ∀ a, Kernels (rank r (A a))) : Prop :=
  ∀ {n : ℕ} (i : Fin n → Index r) (a b : I) (ha : Fits i (A a)) (hb : Fits i (A b)),
    Agree (F a (liftWord i ha)) (F b (liftWord i hb))

def Extends (D : Kernels r) (A : I → Set S) (F : ∀ a, Kernels (rank r (A a))) : Prop :=
  ∀ a, @select _ _ _ D (Subtype.val : A a → S) = @F a

variable {D E : Kernels r}

theorem Extends.read (e : Extends D A F) (i : Fin n → Index r) (a : I)
    (h : Fits i (A a)) : D i = F a (liftWord i h) :=
  congrFun (congrFun (e a) n) (liftWord i h)

theorem Extends.unique (e : Extends D A F) (f : Extends E A F) (hc : Covers A) :
    @D = @E := by
  funext n i
  obtain ⟨a,h⟩ := hc.word i
  exact (e.read i a h).trans (f.read i a h).symm

def inclusion {s : Finset S} {t : Set S} (h : (↑s : Set S) ⊆ t) (x : s) : t :=
  ⟨x.1,h x.2⟩

theorem Extends.finite (e : Extends D A F) (s : Finset S) (a : I)
    (hs : (↑s : Set S) ⊆ A a) :
    @select _ _ _ D (Subtype.val : s → S) = @select _ _ _ (F a) (inclusion hs) := by
  funext n i
  exact e.read (index (Subtype.val : s → S) ∘ i) a (fun k => hs (i k).1.2)

theorem Extends.axioms (e : Extends D A F) (hc : Covers A)
    (hf : ∀ a, WightmanAxioms (F a)) : WightmanAxioms D := by
  apply (finite_iff D).mpr
  intro s
  obtain ⟨a,hs⟩ := hc s
  rw [e.finite s a hs]
  exact pullback (hf a) (inclusion hs)

/-- Each word can use its own subsystem. The positivity proof then
collects the entire finite matrix in a single larger subsystem. -/
theorem assemble (hc : Covers A) (hf : ∀ a, WightmanAxioms (F a))
    (h : Compatible A F) : ∃! D : Kernels r, Extends D A F ∧ WightmanAxioms D := by
  classical
  let D : Kernels r := fun {_} i =>
    F (hc.word i).choose (liftWord i (hc.word i).choose_spec)
  have e : Extends D A F := by
    intro a
    funext n i
    let j := index (Subtype.val : A a → S) ∘ i
    exact (h j _ a (hc.word j).choose_spec (fun k => (i k).1.2)).eq
      ((hf _).tails _) ((hf _).tails _)
  exact ⟨@D,⟨e,e.axioms hc hf⟩,fun E he => he.1.unique e hc⟩

/-- A global solution forces all mixed overlap conditions, including at
order zero. No comparison of the Hilbert spaces enters the criterion. -/
theorem criterion (hc : Covers A) :
    ((∀ a, WightmanAxioms (F a)) ∧ Compatible A F) ↔
      ∃! D : Kernels r, Extends D A F ∧ WightmanAxioms D := by
  refine ⟨fun h => assemble hc h.1 h.2, ?_⟩
  rintro ⟨D,⟨e,hd⟩,_⟩
  constructor
  · intro a
    rw [← e a]
    exact pullback hd _
  intro n i a b ha hb
  rw [← e.read i a ha,← e.read i b hb]
  exact ⟨allTimes n,fun _ _ => rfl⟩

/-- Null Borel sets can be tested on the covering subsystems. In particular,
the global support is the closure of the union of the subsystem supports. -/
theorem Extends.spectrum (e : Extends D A F) (hc : Covers A)
    {M : Model (TensorLabels.Space r)} (hm : Represents D M)
    {N : ∀ a, Model (TensorLabels.Space (rank r (A a)))}
    (hn : ∀ a, Represents (F a) (N a)) {V : Set H4} (ho : MeasurableSet V) :
    M.data.J.projection V = 0 ↔ ∀ a, (N a).data.J.projection V = 0 := by
  constructor
  · intro hz a
    apply subsystem_zero (Subtype.val : A a → S) hm _ ho hz
    rw [e a]
    exact hn a
  intro hz
  apply (null_iff hm ho).mpr
  intro s
  obtain ⟨a,hs⟩ := hc s
  apply subsystem_zero (inclusion hs) (hn a) _ ho (hz a)
  rw [← e.finite s a hs]
  exact (pullback hm.axioms _).represents

end TensorWightman.QFT.WickOverlap
