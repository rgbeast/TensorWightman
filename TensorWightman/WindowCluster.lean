module

public import TensorWightman.ClusterPairs

@[expose] public section

/-!
# A clustering test in each sample window

Only pairs with the same list of components need to be tested.
There is no rate assumption and the displacements are integer
steps on one spatial axis.
-/

noncomputable section
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Tube JointVacuum Reconstruction EuclideanStates
open Fields (Index)

variable {n : ℕ}

theorem EuclideanStates.Window.limit (V : Window n) {I : Type} {L : Filter I}
    {A : I → Functional n} {T : Functional n}
    (hb : ∀ f, Schwartz.BoundedAt A (product f))
    (ha : ∀ᶠ i in L, TailSupport (A i)) (ht : TailSupport T)
    (he : ∀ q, Tendsto (fun i => A i (V.test q)) L (𝓝 (T (V.test q)))) :
    ∀ F, Tendsto (fun i => A i F) L (𝓝 (T F)) := by
  intro F
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro u hu
  obtain ⟨B,w⟩ := JointVacuum.ultralimit u A hb
  have hs := TailSupport.of_limit (ha.filter_mono hu) w
  have eq : B = T := by
    apply sub_eq_zero.mp
    apply V.determine
    · intro f hf hz
      change B (toPosition n f) - T (toPosition n f) = 0
      exact sub_eq_zero.mpr ((hs f hf hz).trans (ht f hf hz).symm)
    intro q
    exact sub_eq_zero.mpr (tendsto_nhds_unique (w _) ((he q).mono_left hu))
  rw [← eq]
  exact w F

namespace ComponentData
variable {Tag : Type} {r : Tag → ℕ} {D : Kernels r} {z : ℕ → H4}

theorem Kinematics.factorizes_right (h : Kinematics D) (a : TestPacket r)
    (j : Fin n → Index r) (V : Window n)
    (he : ∀ q, Factorizes D z a ⟨n,j,V.test q⟩) (F : JointTest n) :
    Factorizes D z a ⟨n,j,F⟩ := by
  let A (k) := row D (a.move (-(z k))) j
  let T : Functional n := conj (D a.labels a.test) • D j
  have hA (k) (G) : A k G = mixed D a ((⟨n,j,G⟩ : TestPacket r).move (z k)) :=
    (h.left_move a ⟨n,j,G⟩ (z k)).symm
  have hb (f) : Schwartz.BoundedAt A (product f) := by
    let b : TestPacket r := ⟨n,j,product f⟩
    refine ⟨Real.sqrt (mixed D a a).re * Real.sqrt (mixed D b b).re,fun k => ?_⟩
    rw [hA]
    exact h.mixed_bound a _ _
  have ht : TailSupport T := by
    intro f hf hz
    change conj _ * D j (toPosition n f) = 0
    rw [show D j (toPosition n f) = 0 from tails_of_conserved (h.spectrum j) f hf hz,mul_zero]
  have hs : ∀ᶠ k in atTop, TailSupport (A k) := Eventually.of_forall fun k => h.row_support _ _
  have hv (q) : Tendsto (fun k => A k (V.test q)) atTop (𝓝 (T (V.test q))) :=
    (he q).congr' (Eventually.of_forall fun k => (hA k _).symm)
  exact (V.limit hb hs ht hv F).congr' (Eventually.of_forall fun k => hA k F)

theorem Kinematics.factorizes_pair (h : Kinematics D)
    {m : ℕ} (i : Fin n → Index r) (j : Fin m → Index r) (V : Window n) (W : Window m)
    (he : ∀ p q, Factorizes D z ⟨n,i,V.test p⟩ ⟨m,j,W.test q⟩)
    (F : JointTest n) (G : JointTest m) :
    Factorizes D z ⟨n,i,F⟩ ⟨m,j,G⟩ := by
  have hh (p) := h.factorizes_right _ j W (he p) G
  have hh' := h.factorizes_right _ i V (fun p => h.swap_limit (hh p)) F
  simpa only [neg_neg] using! h.swap_limit hh'

def WindowClusters (D : Kernels r) (V : Windows (Index r)) : Prop :=
  ∀ {n : ℕ} (i : Fin n → Index r) (p q : (V i).Nodes),
    Factorizes D Testing.steps ⟨n,i,(V i).test p⟩ ⟨n,i,(V i).test q⟩

theorem window_cluster_iff (V : Windows (Index r)) :
    WightmanAxioms D ↔ Kinematics D ∧ WindowClusters D V := by
  refine ⟨fun h => ⟨h.kinematics,fun _ _ _ => h.mixed_limit Testing.escapes _ _⟩,?_⟩
  rintro ⟨h,he⟩
  apply h.wightman_of_diagonal_steps
  rintro ⟨n,i,F⟩
  exact h.factorizes_pair i i (V i) (V i) (he i) F F

end ComponentData
end TensorWightman.QFT
