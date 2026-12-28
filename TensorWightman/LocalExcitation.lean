module

public import TensorWightman.FiniteGram

@[expose] public section

/-!
# Testing nontriviality with local two-point distributions

If the orthogonal complement of the vacuum is nonzero, then some
single generating field excites it with a compact test supported
in any prescribed nonempty open region. Knowledge of the one- and
two-point functions therefore decides this issue.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Tube Reconstruction JointVacuum
open ComponentData (ComponentList Kernels read adjointList WightmanAxioms)
open Corr (SpaceTest)
open Fields (Index)

variable {Tag : Type} {r : Tag → ℕ} {D B : Kernels r} {U : Set H4}

namespace ComponentData

def HasExcitation (D : Kernels r) : Prop :=
  ∃ l : ComponentList r, read D (adjointList l ++ l) ≠ conj (read D l) * read D l

def LocalExcitation (D : Kernels r) (U : Set H4) : Prop :=
  ∃ i : Index r, ∃ f : SpaceTest, Reeh.Inside U f ∧
    read D [(i,Corr.adj f),(i,f)] ≠ conj (read D [(i,f)]) * read D [(i,f)]

end ComponentData

namespace OperatorTheory.System.Matches
open ComponentData (HasExcitation LocalExcitation)
variable {X : System r} (h : X.Matches D)
include h

theorem centered (l : ComponentList r) :
    X.S.data.o.Q (X.ket l) = 0 ↔ read D (adjointList l ++ l) =
      conj (read D l) * read D l := by
  let o := X.S.data.o
  have he : ⟪X.ket l,o.Q (X.ket l)⟫_ℂ = read D (adjointList l ++ l) -
      conj (read D l) * read D l := by
    change ⟪X.ket l,X.ket l - o.P (X.ket l)⟫_ℂ = _
    rw [inner_sub_right,h.gram,o.project,inner_smul_right,← inner_conj_symm _ o.Ω,
      show ⟪o.Ω,X.ket l⟫_ℂ = read D l from h.values l,mul_comm]
  conv_rhs => rw [← sub_eq_zero,← he]
  constructor
  · intro hz
    rw [show o.Q (X.ket l) = 0 from hz,inner_zero_right]
  intro hz
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  change ⟪X.ket l - o.P (X.ket l),o.Q (X.ket l)⟫_ℂ = 0
  rw [inner_sub_left,hz,o.project,inner_smul_left,o.orthogonal,mul_zero,sub_zero]

theorem excited_iff :
    HasExcitation D ↔ ∃ u : X.E, ⟪X.S.Ω,u⟫_ℂ = 0 ∧ u ≠ 0 := by
  constructor
  · rintro ⟨l,hl⟩
    exact ⟨_,X.S.data.o.orthogonal _,mt (h.centered l).mp hl⟩
  rintro ⟨u,hu,hn⟩
  by_contra hne
  apply hn
  apply X.basis_total.test
  intro l
  have hz := (h.centered l).mpr (by_contra fun hi => hne ⟨l,hi⟩)
  have he : X.ket l = X.expectation l • X.S.Ω := sub_eq_zero.mp hz
  change ⟪X.ket l,u⟫_ℂ = 0
  rw [he,inner_smul_left,hu,mul_zero]

theorem local_excited (hu : IsOpen U) (hne : U.Nonempty) :
    HasExcitation D ↔ LocalExcitation D U := by
  constructor
  · intro he
    by_contra h0
    have hs (i : Index r) (f : SpaceTest) (hf : Reeh.Inside U f) :
        ∃ c : ℂ, X.field i f X.Ω = c • X.Ω := by
      have hz := (h.centered [(i,f)]).mpr (by_contra fun hi => h0 ⟨i,f,hf,hi⟩)
      exact ⟨X.expectation [(i,f)],Subtype.ext (sub_eq_zero.mp hz)⟩
    have hw (l : ComponentList r) (hl : Reeh.Localized U l) :
        ∃ c : ℂ, polynomial X.field X.Ω l = c • X.Ω := by
      induction l with
      | nil => exact ⟨1,(one_smul ℂ X.Ω).symm⟩
      | cons a l ih =>
        obtain ⟨i,f⟩ := a
        obtain ⟨hf,ht⟩ := Reeh.localized_cons.mp hl
        obtain ⟨c,hc⟩ := ih ht
        obtain ⟨d,hd⟩ := hs i f hf
        exact ⟨c*d,by rw [polynomial,hc,map_smul,hd,smul_smul]⟩
    obtain ⟨u,hu₀,hn⟩ := h.excited_iff.mp he
    apply hn
    apply (X.local_total hu hne).test
    rintro ⟨l,hl⟩
    obtain ⟨c,hc⟩ := hw l hl
    change ⟪(polynomial X.field X.Ω l : X.E),u⟫_ℂ = 0
    rw [hc,Submodule.coe_smul_of_tower,inner_smul_left,show ⟪(X.Ω : X.E),u⟫_ℂ = 0 from hu₀,mul_zero]
  rintro ⟨i,f,_,hf⟩
  exact ⟨[(i,f)],hf⟩

end OperatorTheory.System.Matches

namespace ComponentData

theorem WightmanAxioms.local_excitation (h : WightmanAxioms D)
    (hu : IsOpen U) (hne : U.Nonempty) : HasExcitation D ↔ LocalExcitation D U :=
  (OperatorTheory.onCore_matches h.represents).local_excited hu hne

theorem SameThrough.excitation {n : ℕ} (he : SameThrough D B n) (hn : 2 ≤ n)
    (h : WightmanAxioms D) (k : WightmanAxioms B) : HasExcitation D ↔ HasExcitation B := by
  rw [h.local_excitation isOpen_univ univ_nonempty,k.local_excitation isOpen_univ univ_nonempty]
  apply exists_congr
  intro i
  apply exists_congr
  intro f
  rw [he.read_eq [(i,Corr.adj f),(i,f)] hn,he.read_eq [(i,f)] (Nat.le_trans (by decide : 1 ≤ 2) hn)]

end ComponentData
end TensorWightman.QFT
