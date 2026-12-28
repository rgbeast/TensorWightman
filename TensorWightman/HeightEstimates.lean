module

public import TensorWightman.RayBoundary
public import TensorWightman.ForwardUniqueness

@[expose] public section

/-!
# Bounds on bounded sets of imaginary parts

A polynomial in reciprocal cone margins is allowed near the edge.
The constants and orders may depend on the height cutoff. Nothing
is assumed as the imaginary part tends to infinity.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real

namespace TensorWightman.QFT.Forward
open Profile Tube JointVacuum
open Scalar.TimeFirst (transport Test)

variable {n : ℕ} {J : Set (Fin n)} {G : ComplexPoints n → ℂ}
    {I : Type} {F : I → ComplexPoints n → ℂ} {A : I → Functional n} {T : Functional n} {y v : RealPoints n}

/-- Uniform control up to the boundary at bounded heights. -/
def HeightBounds (J : Set (Fin n)) (F : I → ComplexPoints n → ℂ) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, ∃ N M : ℕ, 0 < C ∧
    ∀ i, ∀ c : ℝ, 0 < c → c ≤ 1 → ∀ x y : RealPoints n, ‖y‖ ≤ R → Margin J c y →
      ‖F i (point x y)‖ ≤ C / c^N * (1 + ‖x‖)^M

def HeightBound (J : Set (Fin n)) (G : ComplexPoints n → ℂ) : Prop :=
  HeightBounds J (fun _ : Unit => G)

theorem family_height {C : ℝ} {N : ℕ} (h : ∀ i, Estimate J (A i) C N) (hC : 0 < C) :
    HeightBounds J (fun i => kernel J (A i)) := by
  intro R hR
  refine ⟨C * (1+R+(1:ℝ)⁻¹)^N,N,N,by positivity,fun i c hc hc' x y hr hm => ?_⟩
  apply (h i c hc hc' _ (by rw [imag_point]; exact hm)).trans
  rw [mul_div_assoc,mul_assoc,← div_pow,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply pow_le_pow_left₀ (by positivity)
  simpa using! scaled_bound hc hc' zero_lt_one hr x

theorem Estimate.height {C : ℝ} {N : ℕ} (h : Estimate J T C N) (hC : 0 < C) :
    HeightBound J (kernel J T) :=
  family_height (A := fun _ : Unit => T) (fun _ => h) hC

theorem HeightBounds.at_index (h : HeightBounds J F) (i : I) : HeightBound J (F i) := by
  intro R hR
  obtain ⟨C,N,M,hC,hb⟩ := h R hR
  exact ⟨C,N,M,hC,fun _ => hb i⟩

theorem HeightBound.regular (h : HeightBound J G) (hd : DifferentiableOn ℂ G (domain J)) :
    Regular J G := by
  refine ⟨hd,fun K hk he => ?_⟩
  obtain ⟨R,hR⟩ := hk.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨c,hc,hc',hm⟩ := compact_margin hk he
  obtain ⟨C,N,M,hC,hb⟩ := h |R| (abs_nonneg _)
  exact ⟨C/c^N,M,by positivity,fun x y hy =>
    hb () _ hc hc' _ _ ((hR _ hy).trans (le_abs_self _)) (hm y hy)⟩

lemma scaled_margin {c s : ℝ} (hm : Margin J c y) (hs : 0 < s) :
    Margin J (s*c) (s • y) := by
  intro i hi
  rw [margin_smul hs.le]
  exact mul_le_mul_of_nonneg_left (hm i hi) hs.le

lemma directions_add (hy : y ∈ Directions J) (hv : v ∈ Directions J) : y+v ∈ Directions J :=
  fun i hi => lt_of_lt_of_le (add_pos (hy i hi) (hv i hi)) (margin_add _ _ _)

def liftHeight (G : ComplexPoints n → ℂ) (v : RealPoints n) (z : ComplexPoints n) :=
  G (z + point 0 v)

lemma liftHeight_apply (G : ComplexPoints n → ℂ) (x y v : RealPoints n) :
    liftHeight G v (point x y) = G (point x (y+v)) := by
  rw [liftHeight,add_point,add_zero]

theorem Regular.lift (h : Regular J G) (hv : v ∈ Directions J) :
    Regular J (liftHeight G v) := by
  constructor
  · refine h.holomorphic.comp (differentiable_id.add_const (point 0 v)).differentiableOn ?_
    intro z hz
    have he : imagPart (z + point 0 v) = imagPart z + v := by
      funext i j
      simp [imagPart,point]
    change imagPart (z + point 0 v) ∈ Directions J
    rw [he]
    exact directions_add hz hv
  intro K hk he
  obtain ⟨C,N,hC,hb⟩ := h.growth _ (hk.image (continuous_id.add continuous_const))
    (image_subset_iff.mpr fun _ hy => directions_add (he hy) hv)
  exact ⟨C,N,hC,fun x y hy => by
    rw [liftHeight_apply]
    exact hb x _ (mem_image_of_mem _ hy)⟩

lemma smul_norm_le {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (v : RealPoints n) : ‖t • v‖ ≤ ‖v‖ := by
  rw [norm_smul,Real.norm_of_nonneg ht.le]
  exact mul_le_of_le_one_left (norm_nonneg _) ht'

theorem HeightBounds.lifts (h : HeightBounds J F) (hy : y ∈ Directions J)
    {K : Type} {a : K → RealPoints n} {R : ℝ} (hR : 0 ≤ R)
    (ha : ∀ i, ‖a i‖ ≤ R) (hm : ∀ i, Margin J 0 (a i)) :
    RayBound (fun i : I × K => liftHeight (F i.1) (a i.2)) y := by
  obtain ⟨C,N,M,hC,hb⟩ := h (‖y‖ + R) (by positivity)
  obtain ⟨c,hc,hc',he⟩ := margin_exists hy
  refine ⟨C/c^N,N,M,by positivity,fun i s hs hs' x => ?_⟩
  simp only [liftHeight_apply]
  rw [div_div,← mul_pow,mul_comm c s]
  apply hb i.1 _ (mul_pos hs hc) ((mul_le_of_le_one_left hc.le hs').trans hc')
  · exact (norm_add_le _ _).trans (add_le_add (smul_norm_le hs hs' _) (ha i.2))
  exact fun j hj => (le_add_of_le_of_nonneg (scaled_margin he hs j hj) (hm i.2 j hj)).trans
    (margin_add _ _ _)

theorem HeightBounds.ray (h : HeightBounds J F) (hy : y ∈ Directions J) :
    RayBound F y := by
  obtain ⟨C,N,M,hC,hb⟩ := h ‖y‖ (norm_nonneg _)
  obtain ⟨c,hc,hc',he⟩ := margin_exists hy
  refine ⟨C/c^N,N,M,by positivity,fun i s hs hs' x => ?_⟩
  rw [div_div,← mul_pow,mul_comm c s]
  exact hb i _ (mul_pos hs hc) ((mul_le_of_le_one_left hc.le hs').trans hc')
    _ _ (smul_norm_le hs hs' _) (scaled_margin he hs)

end TensorWightman.QFT.Forward
