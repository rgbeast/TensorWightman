module

public import TensorWightman.AnalyticData
public import TensorWightman.LaplaceTranslation

@[expose] public section

/-!
# Normalization, positivity and clustering as point tests on the tubes

No boundary distributions occur in the three tests. At each arity,
clustering uses one spatial sequence and a pair of rational points
from the same open window.
-/

noncomputable section
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.AnalyticData
open Profile Tube Multi JointVacuum EuclideanStates Reconstruction
open Fields (Index)
open Lists (Cut)
open ComponentData (Kernels Kinematics WightmanAxioms laplaceTest reflectionPhase samplePoint
  reflectionEntry embed mixed)
open Forward (afterFirst reflectedPoint wick)

variable {Tag : Type} {r : Tag → ℕ} {D : Kernels r} {F : Family r}
    {V : Windows (Index r)} {n m : ℕ}

def Normalized (F : Family r) : Prop := ∀ i : Fin 0 → Index r, F i 0 = 1

def entry (F : Family r) (s t : Sample V) :=
  reflectionPhase s.2.1 t.2.1 * F ((Cut.atLength _ _).join s.2.1 t.2.1) (samplePoint s t)

def Positive (F : Family r) (V : Windows (Index r)) : Prop :=
  ∀ a, checkProbe (fun s t : Sample V => entry F s t) a

def Spatial (F : Family r) (V : Windows (Index r)) : Prop :=
  ∀ {n : ℕ} (i : Fin n → Index r) (p q : (V i).Nodes),
    Tendsto (fun k => F ((Cut.atLength n n).join i i)
      (reflectedPoint (Cut.atLength n n) (embed p.val) (spatially (embed q.val) (lattice k)))) atTop
      (𝓝 (conj (F i (wick (embed p.val))) * F i (wick (embed q.val))))

lemma empty_laplace (x : Points 0) : laplaceTest x = product 0 := by
  apply (toMomentum 0).injective
  rw [laplaceTest,momentum_position,empty_transform]
  apply SchwartzMap.ext
  intro p
  have he := (Wightman.System.position_germ
    (show x ∈ Tube.positive 0 from fun k => Fin.elim0 k)
    (show Lists.sums p ∈ causal 0 from fun k => Fin.elim0 k)).eq_of_nhds
  change Wightman.System.positionTest x p = 1
  rw [he,Cut.energy,Subsingleton.elim (Wightman.System.lower 0 (Lists.sums p)) 0,
    map_zero,Complex.exp_zero]

theorem Represents.wick_value (h : Represents F D) (i : Fin n → Index r)
    {x : Points n} (hx : x ∈ chamber n) :
    F i (wick x) = D i (laplaceTest (delta n x)) :=
  ((h i).agrees (Forward.wick_domain hx _)).trans ((h i).supported.wick_value hx)

theorem Represents.normalized_iff (h : Represents F D) :
    Normalized F ↔ ∀ i : Fin 0 → Index r, D i (product 0) = 1 := by
  apply forall_congr'
  intro i
  have he := Represents.wick_value h i (show (0 : Points 0) ∈ chamber 0 from fun k => Fin.elim0 k)
  rw [Subsingleton.elim (wick (0 : Points 0)) 0,empty_laplace] at he
  exact ⟨fun e => he.symm.trans e,fun e => he.trans e⟩

theorem Represents.entry_eq (h : Represents F D)
    (hi : ∀ {n : ℕ} (i : Fin n → Index r), ShiftInvariant (D i)) (s t : Sample V) :
    entry F s t = reflectionEntry D s t := by
  rw [entry,ComponentData.reflectionEntry_eq]
  let C := Cut.atLength s.1 t.1
  let i := C.join s.2.1 t.2.1
  exact congrArg (reflectionPhase s.2.1 t.2.1 * ·)
    (((h i).agrees (ComponentData.sample_mem s t)).trans (Forward.reflected_value (hi i)
      (Represents.spectrum h i).tails C ((V _).inside s.2.2.property) ((V _).inside t.2.2.property)))

theorem Represents.shifted (h : Represents F D) (hk : Kinematics D)
    (i : Fin n → Index r) (j : Fin m → Index r)
    {x : Points n} {y : Points m} (hx : x ∈ chamber n) (hy : y ∈ chamber m) (b : Space3) :
    F ((Cut.atLength n m).join i j) (reflectedPoint (Cut.atLength n m) x (spatially y b)) =
      mixed D ⟨n,i,laplaceTest (delta n x)⟩
        ((⟨m,j,laplaceTest (delta m y)⟩ : ComponentData.TestPacket r).move (Last.pos (0,b))) := by
  let C := Cut.atLength n m
  let a := C.join i j
  exact ((h a).agrees (Forward.reflected_mem C hx (spatially_mem hy b))).trans
    ((Forward.reflected_value (hk.invariant a) (Represents.spectrum h a).tails C hx
      (spatially_mem hy b)).trans (hk.shifted_pair i j hx hy b).symm)

theorem Represents.spatial_iff (h : Represents F D) (hk : Kinematics D) (V : Windows (Index r)) :
    Spatial F V ↔ ComponentData.WindowClusters D V := by
  have e {n : ℕ} (i : Fin n → Index r) (p q : (V i).Nodes) (k : ℕ) :=
    Represents.shifted h hk i i ((V _).inside p.property) ((V _).inside q.property) (lattice k)
  unfold Spatial ComponentData.WindowClusters ComponentData.Factorizes
  apply forall_congr'
  intro n
  apply forall_congr'
  intro i
  apply forall_congr'
  intro p
  apply forall_congr'
  intro q
  simp_rw [e i p q,lattice_step,Represents.wick_value h i ((V _).inside p.property),
    Represents.wick_value h i ((V _).inside q.property)]
  rfl

end TensorWightman.QFT.AnalyticData
