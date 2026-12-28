module

public import TensorWightman.OrderedBlocks

@[expose] public section

/-!
# Ordinary tensor positivity, Hermiticity and clustering

Here the labels are component indices. Positivity tests are finite
matrices with arbitrary complex coefficients. The Hermiticity law is a
consequence of positivity, including in arity zero. The cluster condition
uses the normal order in both blocks and no conjugate on the limit.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Tube Reconstruction JointVacuum
open Fields (Index)
open Lists (Cut)

namespace Reconstruction

variable {I : Type}

/-- Positive semidefiniteness of every finite Gram matrix,
with arbitrary repetitions in the list of test packets. -/
def MatrixPositive (K : I → I → ℂ) : Prop :=
  ∀ {α : Type} (s : Finset α) (a : α → I) (c : α → ℂ),
    ∃ b : ℝ, 0 ≤ b ∧ (∑ i ∈ s, ∑ j ∈ s, conj (c i) * c j * K (a i) (a j)) = (b : ℂ)

theorem matrix_iff (K : I → I → ℂ) : MatrixPositive K ↔ KernelPositive K := by
  constructor
  · intro h f
    obtain ⟨b,hb,he⟩ := h f.support id f
    have hf : form K f f = (b : ℂ) := by
      simpa only [form,Finsupp.sum,Finset.mul_sum,mul_assoc,id_eq] using! he
    rw [hf,Complex.ofReal_re,Complex.ofReal_im]
    exact ⟨hb,rfl⟩
  intro h α s a c
  let V := h.realize.vectors
  let u := ∑ i ∈ s, c i • V.ket (a i)
  refine ⟨‖u‖^2,sq_nonneg _,?_⟩
  have he : ⟪u,u⟫_ℂ = ((‖u‖^2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K _
  rw [← he]
  rw [sum_inner]
  simp only [u,inner_sum,inner_smul_left,inner_smul_right,V.gram,mul_assoc,mul_left_comm]

theorem KernelPositive.pull {J : Type} {K : I → I → ℂ}
    (h : KernelPositive K) (f : J → I) : KernelPositive (fun i j => K (f i) (f j)) :=
  (matrix_iff _).mp fun s a c => (matrix_iff K).mpr h s (f ∘ a) c

end Reconstruction

namespace ComponentData

variable {Tag : Type} {r : Tag → ℕ} {n m d : ℕ}

abbrev TestPacket (r : Tag → ℕ) := PositionPacket (Index r)

def vacuum (r : Tag → ℕ) : TestPacket r := ⟨0,Fin.elim0,product 0⟩

def packetStar (a : TestPacket r) : TestPacket r :=
  ⟨a.size,a.labels ∘ Fin.rev,daggerTest a.size a.test⟩

lemma packetStar_twice (a : TestPacket r) : packetStar (packetStar a) = a := by
  simp only [packetStar,rev_twice]
  erw [dagger_twice a.test]

def ordered (D : Kernels r) (a b : TestPacket r) : ℂ :=
  D (Fin.append a.labels b.labels) (JointVacuum.tensor a.test b.test)

lemma mixed_ordered (D : Kernels r) (a b : TestPacket r) :
    mixed D a b = ordered D (packetStar a) b := by
  simp only [mixed,ordered,packetStar,join_order,cross_order]
  rfl

lemma ordered_mixed (D : Kernels r) (a b : TestPacket r) :
    ordered D a b = mixed D (packetStar a) b := by
  rw [mixed_ordered,packetStar_twice]

lemma mixed_vacuum_left (D : Kernels r) (a : TestPacket r) :
    mixed D (vacuum r) a = D a.labels a.test := by
  have he {m d : ℕ} (C : Cut 0 m d) (i : Fin m → Index r) (F : JointTest m) :
      D (C.join Fin.elim0 i) (cross C (product 0) F) = D i F := by
    cases C with
    | start m =>
      have hh : cross (Cut.start m) (product 0) F = F := by
        apply SchwartzMap.ext
        intro x
        rw [cross_apply,empty_product,map_one,one_mul,blocks_start]
      rw [hh,Cut.join]
  exact he (Cut.atLength 0 a.size) a.labels a.test

lemma ordered_vacuum_right (D : Kernels r) (a : TestPacket r) :
    ordered D a (vacuum r) = D a.labels a.test := by
  have hi : Fin.append a.labels (Fin.elim0 : Fin 0 → Index r) = a.labels := by
    apply List.ofFn_injective
    rw [List.ofFn_fin_append,List.ofFn_zero,List.append_nil]
  have hf : JointVacuum.tensor a.test (product (n := 0) 0) = a.test := by
    apply SchwartzMap.ext
    intro x
    rw [tensor_apply,empty_product,mul_one]
    rfl
  change D (Fin.append a.labels Fin.elim0) (JointVacuum.tensor a.test (product (n := 0) 0)) = _
  rw [hi,hf]

theorem hermiticity {D : Kernels r} (h : KernelPositive (mixed D)) (a : TestPacket r) :
    D (a.labels ∘ Fin.rev) (daggerTest a.size a.test) = conj (D a.labels a.test) := by
  let V := h.realize.vectors
  have he : mixed D a (vacuum r) = conj (mixed D (vacuum r) a) := by
    rw [← V.gram,← V.gram,inner_conj_symm]
  rw [mixed_vacuum_left,mixed_ordered,ordered_vacuum_right] at he
  exact he

/-- The left block is in its original order in both the distribution
and the product on the right. The second test is translated. -/
def Clustering (D : Kernels r) : Prop :=
  ∀ v : H4, Last.square v < 0 → ∀ {n m : ℕ} (i : Fin n → Index r) (j : Fin m → Index r)
    (F : JointTest n) (G : JointTest m),
    Tendsto (fun t : ℝ => D (Fin.append i j) (JointVacuum.tensor F (translate m (t • v) G))) atTop
      (𝓝 (D i F * D j G))

theorem ordered_cluster_iff (X : Data r) : Clustering X.D ↔ X.Clusters := by
  constructor
  · intro h v hv a b
    simp only [mixed_ordered,ordered,packetStar,PositionPacket.move]
    rw [← hermiticity X.positive a]
    exact h v hv _ _ _ _
  intro h v hv n m i j F G
  let a : TestPacket r := ⟨n,i,F⟩
  let b : TestPacket r := ⟨m,j,G⟩
  have hh := h v hv (packetStar a) b
  have he : X.D (packetStar a).labels (packetStar a).test = conj (X.D i F) :=
    hermiticity X.positive a
  rw [he,starRingEnd_self_apply] at hh
  simp only [mixed_ordered,packetStar_twice] at hh
  exact hh

end ComponentData
end TensorWightman.QFT
