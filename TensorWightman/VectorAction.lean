module

public import TensorWightman.FrameTopology

@[expose] public section

/-!
# The complexified vector representation

Polarization arguments use a time-first index, while the spacetime test
space is time-last. The maps `Last.out` and `coords` implement the change
of order. Real boosts give exactly the matrices used in Wick rotation.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.TensorLabels
open Profile Pairing Reconstruction
open Fields (unitVec LinearAction)

def realVec : Four →ₗ[ℝ] Pol.Vec where
  toFun p i := (coords p i : ℂ)
  map_add' := by intro p q; ext1 i; simp
  map_smul' := by intro t p; ext1 i; simp [Complex.real_smul]

def unit (i : Fin 4) := coords.symm (EuclideanSpace.single i 1)

lemma real_unit (i : Fin 4) : realVec (unit i) = unitVec i := by
  ext1 j
  by_cases h : i = j <;> simp [realVec,unit,unitVec,h,eq_comm]

lemma expand_real (p : Four) : ∑ i, coords p i • unit i = p := by
  apply coords.injective
  rw [map_sum]
  ext j
  fin_cases j <;> simp [unit,Fin.sum_univ_four]

def column (a : Last.Proper) (i : Fin 4) : Pol.Vec :=
  realVec (Last.out a.val.val (unit i))

theorem column_continuous (i j : Fin 4) : Continuous (fun a : Last.Proper => column a i j) := by
  have hc : Continuous (fun a : Last.Proper => a.val.val) :=
    Units.continuous_val.comp continuous_subtype_val
  have hm : Continuous (fun a : Last.Proper => Last.out a.val.val (unit i)) :=
    Last.pos.symm.continuous.comp (hc.clm_apply continuous_const)
  exact (continuous_apply j).comp (realVec.continuous_of_finiteDimensional.comp hm)

def vector (a : Last.Proper) : Pol.Vec →ₗ[ℂ] Pol.Vec where
  toFun u := ∑ i, u i • column a i
  map_add' := by intro u v; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intro z u; simp [Finset.smul_sum,smul_smul]

lemma apply_unit (a : Last.Proper) (i : Fin 4) : vector a (unitVec i) = column a i := by
  change ∑ k, unitVec i k • column a k = _
  simp [unitVec,ite_smul]

lemma linear_action (a : Last.Proper) : LinearAction (vector a) := by
  intro u j
  simp only [apply_unit]
  change (∑ i, u i • column a i) j = _
  rw [Finset.sum_apply]
  rfl

theorem vector_continuous (u : Pol.Vec) (j : Fin 4) :
    Continuous (fun a => vector a u j) := by
  simp_rw [linear_action _ u j,apply_unit]
  exact continuous_finsetSum _ (fun i _ => continuous_const.mul (column_continuous i j))

lemma on_real (a : Last.Proper) (p : Four) :
    vector a (realVec p) = realVec (Last.out a.val.val p) := by
  change (∑ i, (coords p i : ℂ) • column a i) = _
  conv_rhs => rw [← expand_real p,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,Complex.coe_smul]
  rfl

lemma expand_complex (u : Pol.Vec) : ∑ i, u i • unitVec i = u := by
  ext1 j
  simp [Finset.sum_apply,unitVec]

lemma vector_id (u : Pol.Vec) : vector Frame.idLin u = u := by
  change (∑ i, u i • realVec (Last.out 1 (unit i))) = _
  simp only [Last.out_id,ContinuousLinearMap.id_apply,real_unit,expand_complex]

lemma vector_mul (a b : Last.Proper) (u : Pol.Vec) :
    vector (Frame.mulLin a b) u = vector a (vector b u) := by
  rw [← expand_complex u,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul,map_smul,map_smul,apply_unit,apply_unit,column,column,on_real]
  change _ • realVec (Last.out (a.val.val * b.val.val) _) = _
  rw [Last.out_mul]
  rfl

lemma column_real (a : Last.Proper) (i j : Fin 4) :
    conj (vector a (unitVec i) j) = vector a (unitVec i) j := by
  rw [apply_unit]
  exact Complex.conj_ofReal _

lemma boost_real (d : Axis) (t : ℝ) (p : Four) :
    realVec (B (-d.param t) p) = Pol.realLor d t (realVec p) := by
  have hn : -d.param t = d.param (-t) := by simp [Axis.param]
  rw [hn]
  change realVec (boost (d.param (-t)) p) = _
  have h (q : Four) : realVec q = ![↑q.1,↑q.2.1,↑q.2.2.1,↑q.2.2.2] := by
    ext1 j; fin_cases j <;> rfl
  rw [h,h,d.boost_time,d.boost_space]
  ext1 j
  fin_cases j <;> simp [Pol.realLor,Pol.changePlane,Pol.proj,Pol.E,Pol.E0,dot] <;> ring_nf <;> simp

theorem vector_boost (d : Axis) (t : ℝ) :
    ⇑(vector (Frame.boostAt (-d.param t)).lin) = Pol.realLor d t := by
  funext u j
  let a := (Frame.boostAt (-d.param t)).lin
  rw [linear_action a u j,Fields.expand_lor d t u j]
  apply Finset.sum_congr rfl
  intro i _
  rw [apply_unit,column,show Last.out a.val.val = B (-d.param t) from Frame.linear_boost _,
    boost_real,real_unit]

end TensorWightman.QFT.TensorLabels
