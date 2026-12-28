module

public import TensorWightman.Uniqueness

@[expose] public section

/-! Joint tempered distributions in individual momentum variables. -/
section
open Filter Topology Set Function
open scoped Real InnerProductSpace ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.JointVacuum
open Profile Tube Wightman Reconstruction
open Reconstruction.Functionals (observables physical)
open Modulation (Test)
open Corr (SpaceTest)
open Lists (Cut)
variable {L : Type} [AddCommGroup L] [Module ℂ L]
    {W : Functionals L} {R : Labels L} (h : Conditions W R)
    {n m d : ℕ}

/-- The physical Fourier transform of a time-last test. -/
def transform : SpaceTest →L[ℂ] Test := Corr.forward.comp original

lemma smear_transform (f : SpaceTest) : System.smear (transform f) = f :=
  (congrArg adapt (Corr.right (original f))).trans (adapt_original f)

def wordAt (i : Fin n → L) (f : Fin n → SpaceTest) : Words L :=
  List.ofFn (fun k => (i k,f k))

def elementary (f : Fin n → SpaceTest) := Lists.simple (transform ∘ f)

lemma elementary_apply (f : Fin n → SpaceTest) (p : Points n) :
    elementary f p = ∏ k, transform (f k) (p k) :=
  Lists.simple_eval (transform ∘ f) p

/-- The vector kernel and its vacuum coefficient use one joint
Schwartz test in all the individual momenta. -/
def vector (h : Conditions W R) (i : Fin n → L) : RawTest n →L[ℂ] W.Hilbert :=
  (observables h).system.positions i

def kernel (h : Conditions W R) (i : Fin n → L) : RawTest n →L[ℂ] ℂ :=
  (innerSL ℂ (physical h).o.Ω).comp (vector h i)

theorem value (i : Fin n → L) (f : Fin n → Test) :
    kernel h i (Lists.simple f) = W.W (wordAt i (System.smear ∘ f)) := by
  rw [kernel,ContinuousLinearMap.comp_apply,vector,System.product,System.letters,
    FieldsOn.same_words]
  exact congrFun (Functionals.recovers h) (wordAt i (System.smear ∘ f))

theorem scalar (i : Fin n → L) (f : Fin n → SpaceTest) :
    kernel h i (elementary f) = W.W (wordAt i f) := by
  have he : System.smear ∘ (transform ∘ f) = f := funext fun k => smear_transform (f k)
  rw [elementary,value,he]

/-- Return to the original order and spacetime tests at every arity. -/
def restrict (K : ∀ {k : ℕ}, (Fin k → L) → RawTest k →L[ℂ] ℂ)
    (l : Words L) : ℂ :=
  K (fun j => (l.get j).1) (elementary (fun j => (l.get j).2))

omit [AddCommGroup L] [Module ℂ L] in
lemma word_get (l : Words L) :
    wordAt (fun j => (l.get j).1) (fun j => (l.get j).2) = l :=
  List.ofFn_get l

theorem recovers : restrict (fun {_} i => kernel h i) = W.W := by
  funext l
  rw [restrict,scalar,word_get]

include h in
theorem unique (i : Fin n → L) :
    ∃! K : RawTest n →L[ℂ] ℂ, ∀ f, K (Lists.simple f) = W.W (wordAt i (System.smear ∘ f)) :=
  ⟨kernel h i,value h i,fun _ hk => Lists.ext fun f => (hk f).trans (value h i f).symm⟩

/-- Reflection, conjugation and reversal on the left are built into
the cut and the joint test. No factorization of F or G is required. -/
theorem gram (D : Cut n m d) (i : Fin n → L) (j : Fin m → L)
    (F : RawTest n) (G : RawTest m) :
    kernel h (D.join (W.A ∘ i) j) (System.glued D F G) =
      ⟪vector h i F,vector h j G⟫_ℂ :=
  ((observables h).system.adjoint_kernel D i j F G).symm

structure Packet (L : Type) where
  size : ℕ
  labels : Fin size → L
  test : RawTest size

def mixed (h : Conditions W R) (a b : Packet L) : ℂ :=
  let D := Cut.atLength a.size b.size
  kernel h (D.join (W.A ∘ a.labels) b.labels) (System.glued D a.test b.test)

theorem positive : KernelPositive (mixed h) := by
  have he : mixed h = (fun a b : Packet L =>
      ⟪vector h a.labels a.test,vector h b.labels b.test⟫_ℂ) :=
    funext fun a => funext fun b => gram h (Cut.atLength a.size b.size) _ _ _ _
  rw [he]
  exact Original.positive (fun a : Packet L => vector h a.labels a.test)

lemma fixed : (observables h).system.Fixed := fun x i => R.onLabel_move x i

/-- Agreement on the zero-total-momentum slice near the forward
suffix cone determines the entire reading. -/
theorem slice (i : Fin n → L) {F G : RawTest n}
    (he : ∀ p ∈ causal n, (fun q => F (System.positionsAtZero q)) =ᶠ[𝓝 p]
      (fun q => G (System.positionsAtZero q))) :
    kernel h i F = kernel h i G := by
  have hh := System.slice_eq (fixed h) i (F := Lists.push n F) (G := Lists.push n G) he
  rw [System.push_expected,System.push_expected] at hh
  exact hh

theorem support (i : Fin n → L) (F : RawTest n)
    (hz : ∀ p : Points n, ∑ j, p j = 0 → Lists.sums p ∈ causal n →
      ⇑F =ᶠ[𝓝 p] (fun _ => 0)) : kernel h i F = 0 := by
  refine (slice h i (F := F) (G := 0) ?_).trans (map_zero _)
  intro p hp
  exact (hz _ (System.zero_total p) (System.zero_carrier hp)).comp_tendsto
    ((System.zero_cont n).tendsto p)

end TensorWightman.QFT.JointVacuum
end
end
