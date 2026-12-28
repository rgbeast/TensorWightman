module

public import TensorWightman.TensorSchwinger
public import TensorWightman.EuclideanGerm

@[expose] public section

/-!
# The Schwinger data determine the Lorentzian theory

Apply the inverse Wick phases to each basis polarization. Agreement
on a germ of the ordered Euclidean function determines the original
component distribution. The germ may be chosen independently for each
tuple of components and each arity.
-/

noncomputable section
open MeasureTheory Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.ComponentData
open Profile Tube Reconstruction JointVacuum Multi
open Fields (Index Args basis)
open TensorLabels (Space labels component)
open Wightman.Multiplet (multiplier multiplier_apply)

variable {Tag : Type} {r : Tag → ℕ} {n : ℕ} {D B : Kernels r}

def unwick (v : Pol.Vec) : Pol.Vec := fun k => (multiplier k)⁻¹ * v k

lemma wick_unwick (v : Pol.Vec) : Pol.wick (unwick v) = v := by
  funext k
  have hn : multiplier k ≠ 0 := by simp only [multiplier]; split <;> simp
  rw [multiplier_apply,unwick,← mul_assoc,mul_inv_cancel₀ hn,one_mul]

def inverseBasis (i : Index r) : Args r := Fields.act unwick (basis i)

theorem wick_inverseBasis (i : Index r) : Fields.wick (inverseBasis i) = basis i := by
  change (⟨i.1,fun k => Pol.wick (unwick ((basis i).2 k))⟩ : Args r) = _
  simp only [wick_unwick]
  rfl

lemma wick_component (i : Fin n → Index r) : wickLabels (inverseBasis ∘ i) = component ∘ i := by
  funext k
  simp only [wickLabels,comp_apply,wick_inverseBasis,Wightman.contract_basis]

namespace WightmanAxioms
variable (h : WightmanAxioms D)

include h in
theorem tails (i : Fin n → Index r) : TailSupport (D i) :=
  tails_of_conserved (h.spectrum i)

include h in
theorem boundary (i : Fin n → Index r) (F : JointTest n) :
    Tendsto (fun s : ℝ => ∫ x, F x * regularized (D i) s x) (𝓝[>] 0) (𝓝 (D i F)) :=
  joint_boundary (h.tails i) F

theorem euclidean_component (i : Fin n → Index r) {x : Points n} (hx : x ∈ chamber n) :
    h.schwinger (inverseBasis ∘ i) x = euclidean (D i) x := by
  rw [schwinger,h.fields.schwinger_time (TensorExample.translations h.words) _ hx,h.reading]
  have hl (y : Points n) : laplace D (inverseBasis ∘ i) y = D i (laplaceTest y) := by
    change h.data.lifted (wickLabels (inverseBasis ∘ i)) (laplaceTest y) = _
    rw [wick_component,Data.lifted_component]
    rfl
  rw [hl,euclidean,QFT.value,relative_apply]
  rfl

theorem component_injective (k : WightmanAxioms B) (i : Fin n → Index r)
    {x : Points n} (hx : x ∈ chamber n)
    (he : h.schwinger (inverseBasis ∘ i) =ᶠ[𝓝 x] k.schwinger (inverseBasis ∘ i)) :
    D i = B i := by
  apply germ_injective (h.tails i) (k.tails i) hx
  filter_upwards [he,(chamber_open n).eventually_mem hx] with y hy hy'
  rw [← h.euclidean_component i hy',← k.euclidean_component i hy',hy]

/-- An open germ per independent component is sufficient. -/
def Agrees (h : WightmanAxioms D) (k : WightmanAxioms B) : Prop :=
  ∀ {n : ℕ} (i : Fin n → Index r), ∃ x ∈ chamber n,
    h.schwinger (inverseBasis ∘ i) =ᶠ[𝓝 x] k.schwinger (inverseBasis ∘ i)

theorem agrees_iff (k : WightmanAxioms B) : h.Agrees k ↔ @D = @B := by
  constructor
  · intro he
    funext n i
    obtain ⟨x,hx,he'⟩ := he i
    exact h.component_injective k i hx he'
  intro he
  subst B
  intro n i
  obtain ⟨x,hx⟩ := chamber_nonempty n
  exact ⟨x,hx,EventuallyEq.rfl⟩

theorem schwinger_injective (k : WightmanAxioms B)
    (he : ∀ {n : ℕ} (u : Fin n → Args r) (x : Points n), Injective x →
      h.schwinger u x = k.schwinger u x) : @D = @B := by
  apply (h.agrees_iff k).mp
  intro n i
  obtain ⟨x,hx⟩ := chamber_nonempty n
  exact ⟨x,hx,((chamber_open n).eventually_mem hx).mono fun y hy =>
    he _ y (chamber_injective hy)⟩

theorem unitary_of_germs (k : WightmanAxioms B) (he : h.Agrees k)
    {M N : Model (Space r)} (hm : Represents D M) (hn : Represents B N) :
    ∃! U : M.Space ≃ₗᵢ[ℂ] N.Space, Model.Intertwines (M := M) (N := N) U := by
  have hh := (h.agrees_iff k).mp he
  subst B
  exact hm.unique_unitary hn

end WightmanAxioms
end TensorWightman.QFT.ComponentData
