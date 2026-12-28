module

public import TensorWightman.HeatMatrix
public import TensorWightman.EuclideanShift
public import TensorWightman.SpectralTests

@[expose] public section

/-!
# A fixed-step Euclidean criterion for a gap

The test uses the point function, its reflected two-block values and
one positive time displacement of the second block. There is no energy
operator in the test. For data of Wightman origin, it detects the exact
energy bound, also on rational samples in any positive-time windows.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Tube Multi Reconstruction JointVacuum
open EuclideanStates ComponentData
open Fields (Index)

variable {Tag : Type} {r : Tag → ℕ} {D : Kernels r} {s : ℝ} {I : Type}
    {M : Model (TensorLabels.Space r)}

namespace EuclideanStates

/-- The connected reflected two-block kernel. Each argument can be a
configuration of arbitrary size, with arbitrary contracted indices. -/
def connected (A : Config r → ℂ) (s : ℝ) (F G : Config r) : ℂ :=
  A (theta F + Multi.translate (s,0) G) - conj (A F) * A G

/-- A family of finite positive semidefinite matrix tests at time step `s`. -/
def Bound (A : Config r → ℂ) (v : I → Config r) (s b : ℝ) : Prop :=
  MatrixPositive (fun i j => (Real.exp (-(s*b)) : ℂ) * connected A 0 (v i) (v j) -
    connected A s (v i) (v j))

end EuclideanStates

namespace ComponentData.WightmanAxioms

variable (h : WightmanAxioms D) {F G : Config r}

theorem vacuum_eval (hf : Upper F) :
    ⟪h.reconstruct.data.o.Ω,h.osVector F⟫_ℂ = h.evaluate F :=
  h.fields.vacuum_eval (TensorExample.translations h.words) hf

theorem os_time (hf : Upper F) (hs : 0 ≤ s) :
    h.osVector (Multi.translate (s,0) F) = h.reconstruct.data.heat s (h.osVector F) :=
  h.fields.os_time (TensorExample.translations h.words) hf hs

theorem os_shift (hf : Upper F) (hs : 0 ≤ s) (b : Space3) :
    h.osVector (Multi.translate (s,b) F) =
      h.reconstruct.data.heat s (h.reconstruct.data.spectral.A.T (0,b) (h.osVector F)) :=
  h.fields.os_shift (TensorExample.translations h.words) hf hs b

theorem os_centered (hf : Upper F) (hg : Upper G) (hs : 0 ≤ s) :
    let d := h.reconstruct.data
    ⟪d.o.Q (h.osVector F),d.heat s (d.o.Q (h.osVector G))⟫_ℂ = connected h.evaluate s F G := by
  dsimp only
  rw [h.reconstruct.data.heat_centered,← h.os_time hg hs,
    h.os_inner hf (hg.translate (v := (s,0)) hs),h.vacuum_eval hf,h.vacuum_eval hg]
  rfl

theorem os_difference (hf : Upper F) (hg : Upper G) (hs : 0 ≤ s) (b : ℝ) :
    let d := h.reconstruct.data
    ⟪d.o.Q (h.osVector F),d.difference s b (h.osVector G)⟫_ℂ =
      (Real.exp (-(s*b)) : ℂ) * connected h.evaluate 0 F G - connected h.evaluate s F G := by
  have he := h.os_centered hf hg (le_refl 0)
  dsimp only at he ⊢
  rw [h.reconstruct.data.heat_identity] at he
  rw [h.reconstruct.data.difference_apply,he,h.os_centered hf hg hs]

theorem euclidean_gap {v : I → Config r} (hv : ∀ i, Upper (v i))
    (ht : Last.Total (fun i => h.osVector (v i))) (hs : 0 < s) (b : ℝ) :
    h.reconstruct.data.J.projection {p | p 3 ∈ Ioo 0 b} = 0 ↔ Bound h.evaluate v s b := by
  rw [h.reconstruct.data.heat_matrix_iff ht hs]
  exact iff_of_eq (congrArg MatrixPositive
    (funext fun i => funext fun j => h.os_difference (hv i) (hv j) hs.le b))

theorem gap_iff (hs : 0 < s) (b : ℝ) :
    h.reconstruct.data.J.projection {p | p 3 ∈ Ioo 0 b} = 0 ↔
      Bound h.evaluate (fun F : UpperConfig r => F.val) s b :=
  h.euclidean_gap (fun F => F.property) h.os_total hs b

theorem sampled_gap_iff (V : Windows (Index r)) (hs : 0 < s) (b : ℝ) :
    h.reconstruct.data.J.projection {p | p 3 ∈ Ioo 0 b} = 0 ↔
      Bound h.evaluate (configuration (V := V)) s b :=
  h.euclidean_gap upper (h.sampled_total V) hs b

theorem transfer (m : Represents D M) (b : ℝ) :
    M.data.J.projection {p | p 3 ∈ Ioo 0 b} = 0 ↔
      h.reconstruct.data.J.projection {p | p 3 ∈ Ioo 0 b} = 0 := by
  have ho : IsOpen {p : H4 | p 3 ∈ Ioo 0 b} :=
    isOpen_Ioo.preimage (show Continuous (fun p : H4 => p 3) by fun_prop)
  exact (m.projection_iff ho).trans (h.represents.projection_iff ho).symm

theorem reflected_iff (m : Represents D M) (V : Windows (Index r)) (hs : 0 < s) (b : ℝ) :
    M.data.J.projection {p | p 3 ∈ Ioo 0 b} = 0 ↔
      Bound h.evaluate (configuration (V := V)) s b :=
  (h.transfer m b).trans (h.sampled_gap_iff V hs b)

theorem rayleigh_iff (m : Represents D M) (V : Windows (Index r)) (hs : 0 < s) (b : ℝ) :
    Bound h.evaluate (configuration (V := V)) s b ↔
      ∀ u y, (u,y) ∈ M.data.hamiltonian.graph → ⟪M.data.o.Ω,u⟫_ℂ = 0 →
        b * ‖u‖^2 ≤ (⟪u,y⟫_ℂ).re :=
  (h.reflected_iff m V hs b).symm.trans (M.data.energy_gap_iff b)

end ComponentData.WightmanAxioms
end TensorWightman.QFT
