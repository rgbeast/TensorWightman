module

public import TensorWightman.CountableAxioms
public import TensorWightman.MassBand

@[expose] public section

/-!
# A low-frequency test for uniqueness of the vacuum

The connected diagonal translation coefficient is the coefficient of
the vector with its vacuum component removed. A positive lower bound
for the excitation energy makes its Fourier distribution vanish even
in a neighborhood of zero. Conversely this vanishing forces the
cluster identity before uniqueness of the vacuum has been imposed.
-/

noncomputable section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Reconstruction JointVacuum Last Last.Bochner
open Cluster (pair)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace Last

def below (b : ℝ) : Set H4 := {p | p 3 < b}

lemma below_open (b : ℝ) : IsOpen (below b) :=
  isOpen_lt (show Continuous (fun p : H4 => p 3) by fun_prop) continuous_const

lemma connected_pair (M : Motion E) (o : Vacuum.State E) (ho : ∀ x, M.shift x o.Ω = o.Ω)
    (u : E) (x : H4) :
    pair M (o.Q u) (o.Q u) x = pair M u u x - conj ⟪o.Ω,u⟫_ℂ * ⟪o.Ω,u⟫_ℂ := by
  have hz : ⟪o.Ω,M.shift x (o.Q u)⟫_ℂ = 0 := by
    have hh := M.move_shift (-x) o.Ω (o.Q u)
    rw [neg_neg,ho] at hh
    rw [← hh,o.orthogonal]
  unfold pair
  calc
    _ = ⟪u,M.shift x (o.Q u)⟫_ℂ := by
      change ⟪u - o.P u,_⟫_ℂ = _
      rw [inner_sub_left,o.project,inner_smul_left,hz,mul_zero,sub_zero]
    _ = _ := by
      change ⟪u,M.shift x (u - o.P u)⟫_ℂ = _
      rw [map_sub,inner_sub_right,o.project,_root_.map_smul,ho,inner_smul_right,
        inner_conj_symm,mul_comm]

variable [CompleteSpace E] {b : ℝ}

theorem Data.connected_below (d : Data E) (he : d.J.projection (energyBand b) = 0)
    (u : E) : SpectralZero (pair d.M (d.o.Q u) (d.o.Q u)) (below b) := by
  unfold pair
  rw [d.zero_iff (below_open b),← Wightman.FieldsOn.null_projection d
    (below_open b).measurableSet]
  have hx : band timeAxis b = energyBand b := by
    ext p
    simp only [band,energyBand,mem_ofPred_eq,frequency_time,Complex.ofReal_re]
  rw [← hx] at he
  have hh := d.ae_lower time_timelike he (d.o.orthogonal u)
  apply measure_mono_null (show below b ⊆ {p | ¬ b ≤ (frequency timeAxis p).re} from ?_) (ae_iff.mp hh)
  intro p hp
  rw [mem_ofPred_eq,frequency_time,Complex.ofReal_re]
  exact not_le.mpr hp

end Last

namespace Cluster.WordSystem

variable {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {M : Motion E} {V : Cyclic W.kernel E} [CompleteSpace E] (s : WordSystem M V)
    {b : ℝ}

include s in
lemma projection_zero (hb : 0 < b) (u : E)
    (hz : SpectralZero (pair M u u) (below b)) : s.P u = 0 := by
  have ha := ((s.regular u).spectral_zero_iff (below_open b)).mp hz
  have ho : (s.regular u).lawMeasure {0} = 0 :=
    measure_mono_null (singleton_subset_iff.mpr (show (0 : H4) ∈ below b from hb)) ha
  have hm := (laws s.regular).mass origin u
  change ‖s.P u‖ ^ 2 = ((s.regular u).lawMeasure {0}).toReal at hm
  rw [ho,ENNReal.toReal_zero] at hm
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hm)

include s in
theorem diagonal_limit (hb : 0 < b) (p : Words L)
    (hz : SpectralZero (fun x => W.coefficient p p x - conj (W.W p) * W.W p) (below b)) :
    Tendsto (fun n => W.coefficient p p (ComponentData.Testing.steps n)) atTop
      (𝓝 (conj (W.W p) * W.W p)) := by
  have hv : ⟪V.vacuum.Ω,V.ket p⟫_ℂ = W.W p := V.gram [] p
  have he : pair M (V.vacuum.Q (V.ket p)) (V.vacuum.Q (V.ket p)) =
      fun x => W.coefficient p p x - conj (W.W p) * W.W p := by
    funext x
    rw [connected_pair M V.vacuum s.fixes,hv,s.coefficient]
  rw [← he] at hz
  have hp := s.projection_zero hb _ hz
  change s.P (V.ket p - V.vacuum.P (V.ket p)) = 0 at hp
  rw [map_sub,V.vacuum.project,_root_.map_smul,s.fixes_vacuum,hv,sub_eq_zero] at hp
  have ht := s.limit ComponentData.Testing.escapes (V.ket p) (V.ket p)
  rw [hp,inner_smul_left,hv] at ht
  rw [← s.coefficient]
  exact ht

end Cluster.WordSystem
end TensorWightman.QFT
