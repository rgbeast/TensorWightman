module

public import TensorWightman.Joint

@[expose] public section

/-!
# Restriction of a jointly tempered vacuum family

The input consists of scalar distributions on joint momentum space. We
do not assume a polynomial domain, a Hilbert space or a functional on
lists. In particular the positivity hypothesis is on finite families
of packets with arbitrary arities and joint Schwartz tests.
-/

noncomputable section

open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.JointVacuum
open Profile Tube Wightman Reconstruction
open Modulation (Test)
open Corr (SpaceTest)
open Lists (Cut)

variable {L : Type} {n m d : ℕ}

lemma smear_injective : Injective System.smear := by
  intro f g h
  have h' : adapt (Corr.fromMom f) = adapt (Corr.fromMom g) := h
  have h'' := congrArg original h'
  rw [original_adapt,original_adapt] at h''
  exact (Corr.left f).symm.trans ((congrArg Corr.forward h'').trans (Corr.left g))

lemma transform_smear (f : Test) : transform (System.smear f) = f :=
  smear_injective (smear_transform _)

lemma transform_adjoint (f : SpaceTest) :
    transform (Corr.adj f) = System.reflected (transform f) := by
  apply smear_injective
  rw [smear_transform,System.reflected_smear,smear_transform]

private lemma map_inverse {X Y Z I : Type} (a : X → Y) (b : Y → X)
    (h : ∀ y, a (b y) = y) (F : (I → Y) → Z) (f : I → Y) :
    F (a ∘ (b ∘ f)) = F f :=
  congrArg F (funext fun i => h (f i))

lemma elementary_smear (f : Fin n → Test) :
    elementary (System.smear ∘ f) = Lists.simple f :=
  map_inverse transform System.smear transform_smear (@Lists.simple n) f

lemma wordAt_zero (i : Fin 0 → L) (f : Fin 0 → SpaceTest) :
    wordAt i f = [] := List.ofFn_zero

lemma wordAt_succ (i : Fin (n+1) → L) (f : Fin (n+1) → SpaceTest) :
    wordAt i f = (i 0,f 0)::wordAt (Fin.tail i) (Fin.tail f) := by
  unfold wordAt
  rw [List.ofFn_succ]
  rfl

lemma wordAt_cons (u : L) (g : SpaceTest) (i : Fin n → L) (f : Fin n → SpaceTest) :
    wordAt (Fin.cons u i) (Fin.cons g f) = (u,g)::wordAt i f := by
  rw [wordAt_succ,Fin.cons_zero,Fin.cons_zero,Fin.tail_cons,Fin.tail_cons]

/-- Reading an ordered elementary product from a joint distribution. -/
lemma restrict_wordAt (K : ∀ {k : ℕ}, (Fin k → L) → RawTest k →L[ℂ] ℂ)
    (i : Fin n → L) (f : Fin n → SpaceTest) :
    restrict K (wordAt i f) = K i (elementary f) :=
  congrArg (fun t : Σ k, Fin k → L × SpaceTest =>
    K (fun j => (t.2 j).1) (elementary (fun j => (t.2 j).2)))
    (List.equivSigmaTuple.apply_symm_apply ⟨n,fun j => (i j,f j)⟩)

def packet (l : Words L) : Packet L :=
  ⟨l.length,fun j => (l.get j).1,elementary (fun j => (l.get j).2)⟩

lemma packet_wordAt (i : Fin n → L) (f : Fin n → SpaceTest) :
    packet (wordAt i f) = ⟨n,i,elementary f⟩ :=
  congrArg (fun t : Σ k, Fin k → L × SpaceTest =>
    (⟨t.1,fun j => (t.2 j).1,elementary (fun j => (t.2 j).2)⟩ : Packet L))
    (List.equivSigmaTuple.apply_symm_apply ⟨n,fun j => (i j,f j)⟩)

lemma map_join {X Y : Type} (D : Cut n m d) (u : X → Y)
    (i : Fin n → X) (j : Fin m → X) :
    u ∘ D.join i j = D.join (u ∘ i) (u ∘ j) := by
  induction D with
  | start m => rfl
  | step C ih =>
    rw [Cut.join,Cut.join,ih]
    have e : u ∘ Fin.cons (i 0) j = Fin.cons (u (i 0)) (u ∘ j) := by
      funext k
      refine Fin.cases ?_ (fun a => ?_) k <;> simp
    rw [e]
    rfl

lemma glued_elementary (D : Cut n m d) (f : Fin n → SpaceTest) (g : Fin m → SpaceTest) :
    System.glued D (elementary f) (elementary g) =
      elementary (D.join (Corr.adj ∘ f) g) := by
  have he : transform ∘ (Corr.adj ∘ f) = System.reflected ∘ (transform ∘ f) := by
    funext k
    simp only [comp_apply,transform_adjoint]
  rw [elementary,elementary,elementary,System.glued_element,map_join,he]

variable [AddCommGroup L] [Module ℂ L]

lemma wordAt_join (D : Cut n m d) (A : L →ₛₗ[starRingEnd ℂ] L)
    (i : Fin n → L) (j : Fin m → L) (f : Fin n → SpaceTest) (g : Fin m → SpaceTest) :
    wordAt (D.join (A ∘ i) j) (D.join (Corr.adj ∘ f) g) =
      dagger A (wordAt i f) ++ wordAt j g := by
  induction D with
  | start m => rw [wordAt_zero]; rfl
  | step C ih =>
    rw [Cut.join,Cut.join]
    refine (ih (Fin.tail i) (Fin.cons (A (i 0)) j)
      (Fin.tail f) (Fin.cons (Corr.adj (f 0)) g)).trans ?_
    rw [wordAt_cons,wordAt_succ i f]
    simp [dagger]

/-- Sesquilinear pairing of packets with the left block reversed. -/
def pairing (K : ∀ {k : ℕ}, (Fin k → L) → RawTest k →L[ℂ] ℂ)
    (A : L →ₛₗ[starRingEnd ℂ] L) (a b : Packet L) : ℂ :=
  let D := Cut.atLength a.size b.size
  K (D.join (A ∘ a.labels) b.labels) (System.glued D a.test b.test)

lemma pairing_packet (K : ∀ {k : ℕ}, (Fin k → L) → RawTest k →L[ℂ] ℂ)
    (A : L →ₛₗ[starRingEnd ℂ] L) (l r : Words L) :
    pairing K A (packet l) (packet r) = restrict K (dagger A l ++ r) := by
  have he {n m : ℕ} (i : Fin n → L) (j : Fin m → L) (f : Fin n → SpaceTest) (g : Fin m → SpaceTest) :
      pairing K A (packet (wordAt i f)) (packet (wordAt j g)) =
        restrict K (dagger A (wordAt i f) ++ wordAt j g) := by
    rw [packet_wordAt,packet_wordAt,← wordAt_join (Cut.atLength n m),restrict_wordAt]
    exact congrArg (K _) (glued_elementary _ _ _)
  have hx := he (fun k => (l.get k).1) (fun k => (r.get k).1)
    (fun k => (l.get k).2) (fun k => (r.get k).2)
  simpa only [word_get] using! hx

theorem positive_words (K : ∀ {k : ℕ}, (Fin k → L) → RawTest k →L[ℂ] ℂ)
    (A : L →ₛₗ[starRingEnd ℂ] L) (hp : KernelPositive (pairing K A)) :
    KernelPositive (fun l r => restrict K (dagger A l ++ r)) := by
  let v := hp.realize.vectors
  have e : (fun l r => restrict K (dagger A l ++ r)) =
      (fun l r => ⟪v.ket (packet l),v.ket (packet r)⟫_ℂ) := by
    funext l r
    rw [v.gram,pairing_packet]
  rw [e]
  exact Original.positive (v.ket ∘ packet)

end TensorWightman.QFT.JointVacuum
