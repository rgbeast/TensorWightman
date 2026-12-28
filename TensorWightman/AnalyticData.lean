module

public import TensorWightman.TubeReconstruction
public import TensorWightman.SupportCoordinates
public import TensorWightman.TruncatedRecovery
public import TensorWightman.ForwardSamples

@[expose] public section

/-!
# Mixed tensor hierarchies specified on difference tubes

The input consists of functions, one for each finite word of component
labels. It contains no boundary distributions. One polynomial estimate
near the boundary and separate large-height estimates on each ray
suffice to reconstruct the unique tempered spectral boundary.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.AnalyticData
open Profile Tube JointVacuum EuclideanStates
open Fields (Index)
open ComponentData (Kernels ZeroAbove)
open Forward (RealPoints ComplexPoints afterFirst Directions domain kernel)

abbrev Family {Tag : Type} (r : Tag → ℕ) :=
  ∀ {n : ℕ}, (Fin n → Index r) → ComplexPoints n → ℂ

variable {Tag : Type} {r : Tag → ℕ} {D B : Kernels r} {F : Family r} {n d : ℕ}

/-- Polynomial horizontal bounds on compact sets of heights, the
bound at infinity on each ray and one short-ray bound. -/
def Controlled (G : ComplexPoints n → ℂ) : Prop :=
  ∃ y ∈ Directions (afterFirst n), Forward.RayData (afterFirst n) (fun _ : Unit => G) y

def Regular (F : Family r) : Prop := ∀ {n : ℕ} (i : Fin n → Index r), Controlled (F i)

def Represents (F : Family r) (D : Kernels r) : Prop :=
  ∀ {n : ℕ} (i : Fin n → Index r), Forward.Represents (afterFirst n) (F i) (D i)

def canonical (D : Kernels r) : Family r :=
  fun {n} i => kernel (afterFirst n) (D i)

theorem controlled_iff {G : ComplexPoints n → ℂ} :
    Controlled G ↔ ∃! T, Forward.Represents (afterFirst n) G T := by
  constructor
  · rintro ⟨y,hy,h⟩
    obtain ⟨T,⟨ht,_⟩,_⟩ := h.reconstruct hy
    exact ⟨T (),ht (),fun _ k => k.boundary.unique (ht ()).boundary⟩
  rintro ⟨T,h,_⟩
  obtain ⟨y,hy⟩ := Forward.directions_nonempty (afterFirst n)
  exact ⟨y,hy,Forward.Represents.ray_data (A := fun _ => T) (fun _ => h)
    (fun f => ⟨‖T f‖,fun _ => le_rfl⟩) hy⟩

theorem Represents.unique (h : Represents F D) (k : Represents F B) : @D = @B :=
  funext fun _ => funext fun i => (h i).boundary.unique (k i).boundary

theorem Represents.regular (h : Represents F D) : Regular F :=
  fun i => controlled_iff.mpr ⟨D i,h i,fun _ k => k.boundary.unique (h i).boundary⟩

theorem Represents.spectrum (h : Represents F D) (i : Fin n → Index r) : Conserved (D i) :=
  (h i).supported.conserved

theorem regular_iff : Regular F ↔ ∃! D : Kernels r, Represents F D := by
  refine ⟨fun h => ?_,fun ⟨_,h,_⟩ => Represents.regular h⟩
  choose T hT using fun (n : ℕ) (i : Fin n → Index r) => (controlled_iff.mp (h i)).exists
  exact ⟨fun {_} i => T _ i,fun i => hT _ i,fun _ k => Represents.unique k (fun i => hT _ i)⟩

def Regular.boundary (h : Regular F) : Kernels r := (regular_iff.mp h).choose

theorem Regular.represents (h : Regular F) : Represents F h.boundary :=
  (regular_iff.mp h).choose_spec.1

theorem canonical_represents (hs : ∀ {n : ℕ} (i : Fin n → Index r), Conserved (D i)) :
    Represents (canonical D) D :=
  fun i => let h := Forward.conserved_support (hs i)
           ⟨h,h.full_boundary,by intro z _; rfl⟩

theorem regular_through (h : ∀ {n : ℕ}, n ≤ d → ∀ i : Fin n → Index r, Controlled (F i)) :
    ∃! D : Kernels r, ZeroAbove D d ∧ ∀ {n : ℕ}, n ≤ d → ∀ i : Fin n → Index r,
      Forward.Represents (afterFirst n) (F i) (D i) := by
  choose T hT using fun (n : ℕ) (hn : n ≤ d) (i : Fin n → Index r) =>
    (controlled_iff.mp (h hn i)).exists
  let D : Kernels r := fun {n} i => if hn : n ≤ d then T n hn i else 0
  have hz : ZeroAbove D d := fun hn _ => by dsimp only [D]; rw [dite_eq_right (not_le.mpr hn)]
  have hr {n : ℕ} (hn : n ≤ d) (i : Fin n → Index r) :
      Forward.Represents (afterFirst n) (F i) (D i) := by
    dsimp only [D]
    rw [dite_eq_left hn]
    exact hT n hn i
  exact ⟨D,⟨hz,hr⟩,fun _ k => ZeroAbove.unique k.1 hz fun hn i =>
    (k.2 hn i).boundary.unique (hr hn i).boundary⟩

end TensorWightman.QFT.AnalyticData
