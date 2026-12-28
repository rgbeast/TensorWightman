module

public import TensorWightman.WindowExtension
public import TensorWightman.ReflectionEntry

@[expose] public section

/-!
# A spectral test for positivity at selected degrees

A window can be chosen independently for each word. The proof uses
the conserved suffix spectrum of exactly the pairs being tested.
It does not assume that the kernel comes from fields.
-/

noncomputable section
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Tube Multi JointVacuum Reconstruction EuclideanStates
open Fields (Index)
open Lists (Cut)

namespace ComponentData

variable {Tag : Type} {r : Tag → ℕ} {D : Kernels r} {V : Windows (Index r)}
    {P : ℕ → Prop} {n m : ℕ}

abbrev SelectedPackets (r : Tag → ℕ) (P : ℕ → Prop) :=
  {a : TestPacket r // P a.size}

abbrev SelectedSamples (V : Windows (Index r)) (P : ℕ → Prop) :=
  {s : Sample V // P s.1}

def sampleTest (s : Sample V) : TestPacket r :=
  ⟨s.1,s.2.1,(V s.2.1).test s.2.2⟩

def CrossSpectrum (D : Kernels r) (P : ℕ → Prop) : Prop :=
  ∀ {n m : ℕ}, P n → P m → ∀ (i : Fin n → Index r) (j : Fin m → Index r),
    Conserved (D ((Cut.atLength n m).join i j))

def PositiveOn (D : Kernels r) (P : ℕ → Prop) : Prop :=
  MatrixPositive (fun a b : SelectedPackets r P => mixed D a.val b.val)

def LaplacePositive (D : Kernels r) (V : Windows (Index r)) (P : ℕ → Prop) : Prop :=
  MatrixPositive (fun s t : SelectedSamples V P => mixed D (sampleTest s.val) (sampleTest t.val))

def pick (V : Windows (Index r)) (i : Fin n → Index r) (hi : P n)
    (a : (V i).Nodes) : SelectedSamples V P := ⟨⟨n,i,a⟩,hi⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A Gram realization of just the sample tests extends to all tests
of the indicated degrees, in the same Hilbert space. -/
theorem CrossSpectrum.extend (h : CrossSpectrum D P) (u : SelectedSamples V P → E)
    (hu : ∀ s t, ⟪u s,u t⟫_ℂ = mixed D (sampleTest s.val) (sampleTest t.val)) :
    ∃ A : ∀ n, (Fin n → Index r) → P n → JointTest n →L[ℂ] E,
      (∀ s : SelectedSamples V P, A _ s.val.2.1 s.property ((V s.val.2.1).test s.val.2.2) = u s) ∧
      ∀ a b : SelectedPackets r P,
        ⟪A _ a.val.labels a.property a.val.test,A _ b.val.labels b.property b.val.test⟫_ℂ =
          mixed D a.val b.val := by
  have hei {n m : ℕ} (i : Fin n → Index r) (hi : P n) (j : Fin m → Index r) (hj : P m) :
      ∀ a b, ⟪(u ∘ pick V i hi) a,(u ∘ pick V j hj) b⟫_ℂ =
        D ((Cut.atLength n m).join i j) (cross (Cut.atLength n m) ((V i).test a) ((V j).test b)) :=
    fun a b => hu _ _
  choose A hA using fun n (i : Fin n → Index r) (hi : P n) =>
    (Window.extend (h hi hi i i) (hei i hi i hi)).exists
  refine ⟨A,?_,fun a b => Window.inner_closed _ (h a.property b.property a.val.labels b.val.labels)
    (hei _ a.property _ b.property) (hA _ _ _ _) (hA _ _ _ _)⟩
  rintro ⟨⟨n,i,a⟩,hi⟩
  exact Window.single_valued (h hi hi i i) (hei i hi i hi) (hA n i hi _)
    (subset_closure (Submodule.subset_span (Or.inr ⟨a,rfl⟩)))

theorem CrossSpectrum.positive_iff (h : CrossSpectrum D P) (V : Windows (Index r)) :
    PositiveOn D P ↔ LaplacePositive D V P := by
  constructor
  · intro hp I s a c
    exact hp s (fun i => ⟨sampleTest (a i).val,(a i).property⟩) c
  intro hp
  let K (s t : SelectedSamples V P) := mixed D (sampleTest s.val) (sampleTest t.val)
  let U : Realization K := ((matrix_iff K).mp hp).realize
  obtain ⟨A,_,hA⟩ := h.extend (V := V) (E := U.Space) U.vectors.ket U.vectors.gram
  let f := fun a : SelectedPackets r P => A _ a.val.labels a.property a.val.test
  have he : (fun a b : SelectedPackets r P => mixed D a.val b.val) =
      fun a b => ⟪f a,f b⟫_ℂ := funext fun a => funext fun b => (hA a b).symm
  rw [PositiveOn,he]
  exact (matrix_iff _).mpr (Original.positive f)

end ComponentData
end TensorWightman.QFT
