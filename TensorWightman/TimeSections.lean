module

public import TensorWightman.ForwardWick
public import TensorWightman.ForwardUniqueness

/-!
# Identifying a wave analytic only in time

The comparison uses one complex line at a time. No differentiability
in space is required of the comparison function. The conversion from
iterated Euclidean spaces to time-first events preserves volume.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Function Filter Topology MeasureTheory
open scoped Real
open TensorWightman TensorWightman.QFT
open Profile Tube JointVacuum Forward Scalar.TimeFirst

namespace TensorWightman.QFT.TimeSections
variable {n : ℕ}

abbrev Config (n : ℕ) := PiLp 2 (fun _ : Fin n => H4)
abbrev X (n : ℕ) := Fin n → EuclideanSpace ℝ (Fin 3)
abbrev Z (n : ℕ) := Fin n → ℂ
abbrev Grid (n : ℕ) := (_ : Fin n) × Fin 4

def dropLp (n : ℕ) : Config n ≃L[ℝ] Positions n :=
  PiLp.continuousLinearEquiv 2 ℝ _

lemma curry_volume (n : ℕ) : MeasurePreserving
    (MeasurableEquiv.piCurry (fun _ : Fin n => fun _ : Fin 4 => ℝ)).symm := by
  let e := (MeasurableEquiv.piCurry (fun _ : Fin n => fun _ : Fin 4 => ℝ)).symm
  refine ⟨e.measurable,?_⟩
  change Measure.map e volume = (volume : Measure (Grid n → ℝ))
  rw [volume_pi]
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
  have he : e ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun i : Fin n => Set.univ.pi (fun j : Fin 4 => s ⟨i,j⟩)) := by
    ext f
    simp only [mem_preimage,Set.mem_univ_pi]
    exact ⟨fun h i j => h ⟨i,j⟩,fun h p => h p.1 p.2⟩
  rw [he,Measure.pi_pi,Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun _ _ => volume_pi_pi _

lemma drop_volume (n : ℕ) : MeasurePreserving (dropLp n) := by
  let c := LinearIsometryEquiv.piLpCurry ℝ 2 (fun _ : Fin n => fun _ : Fin 4 => ℝ)
  have h := MeasurePreserving.symm _ (curry_volume n)
  have v := volume_preserving_pi (ι := Fin n) (α' := fun _ => Fin 4 → ℝ)
    (β' := fun _ => H4) (f := fun _ => WithLp.toLp 2)
    fun _ => PiLp.volume_preserving_toLp (Fin 4)
  exact v.comp (h.comp ((PiLp.volume_preserving_ofLp (Grid n)).comp c.symm.measurePreserving))

def up (a : Fin n → ℝ) : RealPoints n := fun i => ![a i,0,0,0]

lemma up_mem {a : Fin n → ℝ} (ha : StrictMono a) :
    up a ∈ Directions (afterFirst n) := by
  intro i hi
  change i.val ≠ 0 at hi
  let j : Fin n := ⟨i.val - 1, by omega⟩
  have hs : step (up a) i = up a i - up a j := by rw [step,dite_eq_right hi]
  have he : Last.spatial (front.symm (step (up a) i)) = 0 := by
    rw [hs]
    ext k
    fin_cases k <;> simp [Last.spatial,back_apply,up]
  rw [margin,he,norm_zero,sub_zero,hs]
  exact sub_pos.mpr (ha (show j < i by change i.val - 1 < i.val; omega))

def times (z : ComplexPoints n) : Z n := fun i => z i 0
def spatial (x : RealPoints n) : X n := fun i => WithLp.toLp 2 (fun j => x i j.succ)
def ordered (n : ℕ) : Set (Z n) := {u | StrictMono fun k => (u k).im}

lemma times_mem {z : ComplexPoints n} (hz : z ∈ domain (afterFirst n)) :
    times z ∈ ordered n := by
  cases n with
  | zero => exact fun k => Fin.elim0 k
  | succ n =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have hi : i.succ.val ≠ 0 := by simp
    have hs := ((directions_iff _).mp hz i.succ hi).1
    rw [step,dite_eq_right hi] at hs
    exact sub_pos.mp hs

/-- Extension by discarding the imaginary spatial coordinates. It only
needs to be holomorphic along the chosen rays. -/
def liftWave (w : Z n → X n → ℂ) (z : ComplexPoints n) :=
  w (times z) (spatial (Forward.realPart z))

variable {w : Z n → X n → ℂ} {a : Fin n → ℝ}

lemma lift_continuous (hc : ContinuousOn (uncurry w) (ordered n ×ˢ univ)) :
    ContinuousOn (liftWave w) (domain (afterFirst n)) := by
  let e (z : ComplexPoints n) := (times z,spatial (Forward.realPart z))
  have he : Continuous e := by
    unfold e times spatial Forward.realPart
    fun_prop
  exact hc.comp he.continuousOn fun _ hz => ⟨times_mem hz, trivial⟩

lemma lift_ray (hd : ∀ x, DifferentiableOn ℂ (fun z => w z x) (ordered n))
    (ha : StrictMono a) (x : RealPoints n) :
    DifferentiableOn ℂ (fun z => liftWave w (ray x (up a) z)) Reeh.upper := by
  have dt : Differentiable ℂ (fun z => times (ray x (up a) z)) := by
    unfold times ray
    fun_prop
  refine ((hd (spatial x)).comp dt.differentiableOn
    (fun _ hz => times_mem (ray_mem x (up_mem ha) hz))).congr ?_
  intro z _
  have hs : spatial (Forward.realPart (ray x (up a) z)) = spatial x := by
    rw [ray_eq,real_point]
    ext i k
    fin_cases k <;> simp [spatial,up]
  simp only [liftWave,hs,Function.comp_apply]

/-- The slice step of Forward.WeakTrace.unique, with one-dimensional
holomorphy in place of holomorphy throughout the tube. -/
theorem slice {J : Set (Fin n)} {G H : ComplexPoints n → ℂ} {y : RealPoints n}
    {u : Scalar.TimeFirst.Test n → ℂ}
    (h : WeakTrace G y u) (k : WeakTrace H y u) (hy : y ∈ Directions J)
    (hg : ContinuousOn G (domain J))
    (hd : ∀ x, DifferentiableOn ℂ (fun z => G (ray x y z)) Reeh.upper)
    (hh : DifferentiableOn ℂ H (domain J)) (p : RealPoints n) :
    G (point p y) = H (point p y) := by
  let B := fun z => G z - H z
  have hz : ZeroTrace B y := by
    intro f hf
    have ht := (h f hf).sub (k f hf)
    rw [sub_self] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hs := directions_smul hy ht
    have hi := ((slice_continuous hg hs).mul f.continuous).integrable_of_hasCompactSupport
      (μ := volume) (hf.mul_left (f := fun x => G (point x (t • y))))
    have hj := ((slice_continuous hh.continuousOn hs).mul f.continuous).integrable_of_hasCompactSupport
      (μ := volume) (hf.mul_left (f := fun x => H (point x (t • y))))
    simp only [B,sub_mul]
    exact (integral_sub hi hj).symm
  have hb : ContinuousOn B (domain J) := hg.sub hh.continuousOn
  apply sub_eq_zero.mp
  apply zero_of_compact_pairings (μ := volume) (slice_continuous hb hy) _ p
  intro f hf
  have hi : Complex.I ∈ Reeh.upper := by simp [Reeh.upper]
  have hp : DifferentiableOn ℂ (smearRay B y f) Reeh.upper :=
    holomorphic_smearing volume (F := fun z x => B (ray x y z)) Reeh.open_upper
      (hb.comp (ray_continuous y).continuousOn fun _ h => ray_mem _ hy h.1)
      (fun x => (hd x).sub (hh.comp (ray_differentiable x y).differentiableOn
        fun _ h => ray_mem x hy h)) f.continuous hf
  have he := Reeh.zero_of_upper_limit hp (hz.smear_limit hb hy hf) hi
  simpa only [smearRay,ray_eq,Complex.I_re,Complex.I_im,zero_smul,add_zero,one_smul] using! he

def shift (r : ℝ) (a : Fin n → ℝ) (x : Config n) : Z n :=
  fun i => (x.ofLp i 3 : ℂ) + (r * a i : ℝ) * Complex.I
def space (x : Config n) : X n := fun i => WithLp.toLp 2 fun j => x.ofLp i j.castSucc

lemma spatial_chart (x : Config n) : spatial (chart n (dropLp n x)) = space x := by
  ext i k
  fin_cases k <;> rfl

lemma lift_shift (w : Z n → X n → ℂ) (r : ℝ) (a : Fin n → ℝ) (x : Config n) :
    liftWave w (point (chart n (dropLp n x)) (r • up a)) =
      w (shift r a x) (space x) := by
  rw [liftWave,real_point,spatial_chart]
  rfl

/-- The tensor values fix the entire boundary distribution in the
Lebesgue conventions of the two coordinate systems. -/
theorem boundary_eq {T : Functional n} {S : SchwartzMap (Config n) ℂ →L[ℂ] ℂ}
    (ht : ∀ f : Fin n → Corr.SpaceTest, ∃ g : SchwartzMap (Config n) ℂ,
      (∀ x, g x = ∏ i, f i (x.ofLp i)) ∧ S g = T (product f)) :
    S.comp (changeVariables (dropLp n)).toContinuousLinearMap = T := by
  apply product_ext
  intro f
  obtain ⟨g,hg,he⟩ := ht f
  have eg : changeVariables (dropLp n) (product f) = g := by
    ext x
    change product f (dropLp n x) = g x
    rw [hg,product_apply]
    rfl
  exact (congrArg S eg).trans he

theorem identify {T : Functional n} {S : SchwartzMap (Config n) ℂ →L[ℂ] ℂ}
    (he : S.comp (changeVariables (dropLp n)).toContinuousLinearMap = T)
    (hs : Carriers.OnCompact (conservedCone n) (T.comp (toPosition n).toContinuousLinearMap))
    (hc : ContinuousOn (uncurry w) (ordered n ×ˢ univ))
    (hd : ∀ x, DifferentiableOn ℂ (fun z => w z x) (ordered n)) (ha : StrictMono a)
    (hb : ∀ f : SchwartzMap (Config n) ℂ,
      Tendsto (fun r : ℝ => ∫ x, w (shift r a x) (space x) * f x) (𝓝[>] 0) (𝓝 (S f)))
    (x : Config n) :
    w (shift 1 a x) (space x) =
      kernel (afterFirst n) T (point (chart n (dropLp n x)) (up a)) := by
  have ht : Forward.Trace (liftWave w) (up a) T := by
    intro f _
    let e := (dropLp n).trans (chart n)
    have hm : MeasurePreserving e := (chart_volume n).comp (drop_volume n)
    rw [← he]
    apply (hb (changeVariables (dropLp n) (transport n f))).congr
    intro r
    rw [← hm.integral_comp e.toHomeomorph.measurableEmbedding]
    simp only [ContinuousLinearEquiv.trans_apply,e,lift_shift]
    rfl
  have hn := difference_tube hs
  rw [← lift_shift w 1 a x,one_smul]
  exact slice ht (hn.trace (up_mem ha)) (up_mem ha)
    (lift_continuous hc) (lift_ray hd ha) hn.holomorphic _

def pack (x : Config n) : Fin n → Four :=
  fun i => (x.ofLp i 3,x.ofLp i 0,x.ofLp i 1,x.ofLp i 2)

def heights (x : Config n) := fun i => x.ofLp i 3
def imaginary (x : Config n) : Z n := fun i => (x.ofLp i 3 : ℂ) * Complex.I
def eraseTime (x : Config n) : Config n :=
  WithLp.toLp 2 (fun i => WithLp.toLp 2 ![x.ofLp i 0,x.ofLp i 1,x.ofLp i 2,0])

lemma shift_imag (x : Config n) : shift 1 (heights x) (eraseTime x) = imaginary x := by
  funext i
  change (↑(0 : ℝ) : ℂ) + (↑(1 * x.ofLp i 3 : ℝ) : ℂ) * Complex.I = _
  simp [imaginary]

lemma space_erase (x : Config n) : space (eraseTime x) = space x := by
  ext i k
  fin_cases k <;> rfl

lemma chart_wick (x : Config n) :
    point (chart n (dropLp n (eraseTime x))) (up (heights x)) = wick (pack x) := by
  funext i
  rw [wick_apply]
  funext k
  fin_cases k
  · change (↑(0:ℝ) : ℂ) + (x.ofLp i 3 : ℂ) * Complex.I = Complex.I * (x.ofLp i 3 : ℂ)
    simp [mul_comm]
  · change (x.ofLp i 0 : ℂ) + (↑(0:ℝ) : ℂ) * Complex.I = (x.ofLp i 0 : ℂ)
    simp
  · change (x.ofLp i 1 : ℂ) + (↑(0:ℝ) : ℂ) * Complex.I = (x.ofLp i 1 : ℂ)
    simp
  · change (x.ofLp i 2 : ℂ) + (↑(0:ℝ) : ℂ) * Complex.I = (x.ofLp i 2 : ℂ)
    simp

end TensorWightman.QFT.TimeSections
