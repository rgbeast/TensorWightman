module

public import TensorWightman.PacketGraph

@[expose] public section

/-!
# The packet monoid and its involution

The arity is part of the packet. Concatenation uses the natural
associativity identification between differently bracketed blocks.
-/

noncomputable section
open Function Set
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.ComponentData
open Profile Tube Reconstruction JointVacuum
open Fields (Index)
open Corr (SpaceTest)

variable {Tag : Type} {r : Tag → ℕ} {n m : ℕ}

theorem packet_ext {i : Fin n → Index r} {j : Fin m → Index r}
    {F : JointTest n} {G : JointTest m} (h : n = m)
    (hi : List.ofFn i = List.ofFn j) (hf : ∀ x : Positions m, F (x ∘ Fin.cast h) = G x) :
    (⟨n,i,F⟩ : TestPacket r) = ⟨m,j,G⟩ := by
  subst m
  rw [List.ofFn_injective hi,show F = G from SchwartzMap.ext (fun x => hf x)]

theorem concatenate_assoc (a b c : TestPacket r) :
    concatenate (concatenate a b) c = concatenate a (concatenate b c) := by
  simp only [concatenate]
  apply packet_ext (Nat.add_assoc a.size b.size c.size)
  · simp only [List.ofFn_fin_append,List.append_assoc]
  intro x
  simp only [tensor_apply,mul_assoc]
  congr 2
  apply congrArg c.test
  all_goals
    funext k
    simp only [comp_apply]
    apply congrArg x
    apply Fin.ext
    simp [Nat.add_assoc]

theorem vacuum_left (a : TestPacket r) : concatenate (vacuum r) a = a := by
  simp only [concatenate,vacuum]
  apply packet_ext (Nat.zero_add a.size)
  · rw [List.ofFn_fin_append,List.ofFn_zero,List.nil_append]
  intro x
  rw [tensor_apply,empty_product,one_mul]
  congr 1
  funext k
  simp only [comp_apply]
  apply congrArg x
  apply Fin.ext
  simp

theorem vacuum_right (a : TestPacket r) : concatenate a (vacuum r) = a := by
  simp only [concatenate,vacuum]
  apply packet_ext (Nat.add_zero a.size)
  · rw [List.ofFn_fin_append,List.ofFn_zero,List.append_nil]
  intro x
  rw [tensor_apply,empty_product,mul_one]
  rfl

theorem packetStar_vacuum (r : Tag → ℕ) : packetStar (vacuum r) = vacuum r := by
  simp only [packetStar,vacuum]
  apply packet_ext rfl
  · rw [List.ofFn_zero,List.ofFn_zero]
  intro x
  erw [dagger_apply,empty_product,map_one]

theorem packetStar_concatenate (a b : TestPacket r) :
    packetStar (concatenate a b) = concatenate (packetStar b) (packetStar a) := by
  simp only [concatenate,packetStar]
  apply packet_ext (Nat.add_comm a.size b.size)
  · simp only [rev_ofFn,List.ofFn_fin_append,List.reverse_append]
  intro x
  erw [dagger_apply,tensor_apply,map_mul,tensor_apply,dagger_apply,dagger_apply,mul_comm]
  congr 3
  all_goals
    funext k
    simp only [comp_apply]
    apply congrArg x
    apply Fin.ext
    simp [Fin.val_rev]
    omega

lemma elementary_word (i : Fin n → Index r) (f : Fin n → SpaceTest) :
    elementaryPacket (wordAt i f) = ⟨n,i,product f⟩ := by
  let l := wordAt i f
  have h : l.length = n := List.length_ofFn
  apply packet_ext h
  · rw [← List.map_ofFn,List.ofFn_get]
    rw [wordAt,List.map_ofFn]
    rfl
  have he : List.ofFn (Prod.snd ∘ l.get) = List.ofFn (f ∘ Fin.cast h) := by
    rw [← List.map_ofFn,List.ofFn_get]
    change (wordAt i f).map Prod.snd = _
    rw [wordAt,List.map_ofFn]
    exact List.ofFn_congr h.symm f
  intro x
  rw [List.ofFn_injective he,product_apply,product_apply]
  exact Equiv.prod_comp (finCongr h) (fun k => f k (x k))

theorem elementary_append (l k : ComponentList r) :
    elementaryPacket (l ++ k) = concatenate (elementaryPacket l) (elementaryPacket k) := by
  conv_lhs =>
    rw [← elementary_at l,← elementary_at k,← append_at,elementary_word]
  simp only [concatenate,elementaryPacket,tensor_products]

theorem elementary_star (l : ComponentList r) :
    packetStar (elementaryPacket l) = elementaryPacket (adjointList l) := by
  conv_rhs => rw [← elementary_at l,adjoint_at,elementary_word]
  simp only [packetStar,elementaryPacket]
  erw [dagger_product (Prod.snd ∘ l.get)]

end TensorWightman.QFT.ComponentData
