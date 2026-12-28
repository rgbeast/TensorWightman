module

public import TensorWightman.EuclideanStates

@[expose] public section

/-!
# Reflection Hilbert spaces from Euclidean data

The construction of the space uses only the supplied point function,
the chosen configurations and positivity of their reflected Gram matrix.
Given a Wightman origin, the rational samples already have a completion
unitarily equivalent to the full physical Hilbert space.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Tube Multi Reconstruction JointVacuum
open EuclideanStates ComponentData
open Fields (Index Args basis)

variable {Tag : Type} {r : Tag → ℕ} {D : Kernels r}
    {I : Type} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

namespace EuclideanStates

/-- A positive kernel and its Hilbert completion. The resulting theory
can be studied before a real-time model has been specified. -/
structure ReflectionData (I : Type) where
  gram : I → I → ℂ
  positive : MatrixPositive gram

def reflect (A : Config r → ℂ) (F : I → Config r)
    (hp : MatrixPositive (fun i j => A (theta (F i) + F j))) : ReflectionData I :=
  ⟨fun i j => A (theta (F i) + F j),hp⟩

namespace ReflectionData
variable (P : ReflectionData I)

/-- Hilbert completion of the complex span modulo the null space. -/
def completion : Realization P.gram := ((matrix_iff P.gram).mp P.positive).realize

abbrev Hilbert := P.completion.Space

def vector : I → P.Hilbert := P.completion.vectors.ket

theorem total : Last.Total P.vector := P.completion.vectors.total

theorem inner (i j : I) : ⟪P.vector i,P.vector j⟫_ℂ = P.gram i j :=
  P.completion.vectors.gram i j

theorem comparison (a : I → E) (ht : Last.Total a)
    (hg : ∀ i j, ⟪a i,a j⟫_ℂ = P.gram i j) :
    ∃! U : P.Hilbert ≃ₗᵢ[ℂ] E, ∀ i, U (P.vector i) = a i := by
  obtain ⟨U,hU⟩ := Gram.unitary (a := P.vector) (b := a)
    (fun i j => (P.inner i j).trans (hg i j).symm) P.total.test ht.test
  refine ⟨U,hU,fun V hV => ?_⟩
  apply LinearIsometryEquiv.ext
  have he : V.toLinearIsometry.toContinuousLinearMap = U.toLinearIsometry.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on P.total
    rintro _ ⟨i,rfl⟩
    exact (hV i).trans (hU i).symm
  exact fun x => DFunLike.congr_fun he x

end ReflectionData

abbrev UpperConfig (r : Tag → ℕ) := {F : Config r // Upper F}

def full (A : Config r → ℂ)
    (hp : MatrixPositive (fun F G : UpperConfig r => A (theta F.val + G.val))) :=
  reflect A (fun F : UpperConfig r => F.val) hp

def sampled (A : Config r → ℂ) (V : Windows (Index r))
    (hp : MatrixPositive (fun s t : Sample V => A (theta (configuration s) + configuration t))) :=
  reflect A configuration hp

end EuclideanStates

namespace ComponentData.WightmanAxioms
variable (h : WightmanAxioms D) (V : Windows (Index r))

def reflected : ReflectionData (UpperConfig r) :=
  EuclideanStates.full h.evaluate (h.time_reflection (fun F : UpperConfig r => F.val)
    fun F => F.property)

def sampled : ReflectionData (Sample V) :=
  EuclideanStates.sampled h.evaluate V (h.time_reflection (fun s : Sample V => configuration s) upper)

/-- Unit vectors are not assumed. The norm is read from the diagonal. -/
def osVector (F : Config r) : h.reconstruct.Space := h.fields.os F

lemma os_inner {F G : Config r} (hf : Upper F) (hg : Upper G) :
    ⟪h.osVector F,h.osVector G⟫_ℂ = h.evaluate (theta F + G) :=
  h.fields.os_gram (TensorExample.translations h.words) hf hg

theorem empty_vector : h.osVector 0 = h.reconstruct.data.o.Ω :=
  h.fields.os_empty (TensorExample.translations h.words)

theorem os_total : Last.Total (fun F : UpperConfig r => h.osVector F.val) :=
  h.fields.os_total (TensorLabels.span r)

theorem sampled_total :
    Last.Total (fun s : Sample V => h.osVector (configuration s)) :=
  h.fields.rational_total (TensorLabels.span r) V

theorem os_comparison :
    ∃! U : h.reflected.Hilbert ≃ₗᵢ[ℂ] h.reconstruct.Space,
      ∀ F : UpperConfig r, U (h.reflected.vector F) = h.osVector F.val :=
  h.reflected.comparison _ h.os_total (fun i j => h.os_inner i.property j.property)

theorem sampled_comparison :
    ∃! U : (h.sampled V).Hilbert ≃ₗᵢ[ℂ] h.reconstruct.Space,
      ∀ s, U ((h.sampled V).vector s) = h.osVector (configuration s) :=
  (h.sampled V).comparison _ (h.sampled_total V) (fun i j => h.os_inner (upper i) (upper j))

def osUnitary := h.os_comparison.exists.choose

lemma os_vector (F : UpperConfig r) :
    h.osUnitary (h.reflected.vector F) = h.osVector F.val :=
  h.os_comparison.exists.choose_spec F

lemma os_vacuum : h.osUnitary (h.reflected.vector ⟨0,Wightman.Multiplet.upper_empty⟩) = h.reconstruct.data.o.Ω :=
  (h.os_vector _).trans h.empty_vector

def sampledUnitary := (h.sampled_comparison V).exists.choose

lemma sampled_vector (s : Sample V) :
    h.sampledUnitary V ((h.sampled V).vector s) = h.osVector (configuration s) :=
  (h.sampled_comparison V).exists.choose_spec s

def intoFull : (h.sampled V).Hilbert ≃ₗᵢ[ℂ] h.reflected.Hilbert :=
  (h.sampledUnitary V).trans h.osUnitary.symm

theorem inclusion (s : Sample V) :
    h.intoFull V ((h.sampled V).vector s) = h.reflected.vector ⟨configuration s,upper s⟩ := by
  apply h.osUnitary.injective
  rw [intoFull,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply,
    h.os_vector,h.sampled_vector]

end ComponentData.WightmanAxioms
end TensorWightman.QFT
