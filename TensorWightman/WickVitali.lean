module

public import TensorWightman.WickIdentity
public import TensorWightman.WindowDensity
public import TensorWightman.NormalFamily

@[expose] public section

/-!
# A Vitali theorem for reflected Wick windows

Convergence on one rational window pair controls all interior
values and first derivatives. The additional hypothesis is only a
local bound near each interior point, eventually along the filter.
No choice of a boundary distribution or growth exponent is needed.
-/

noncomputable section
open Set Function Filter Topology
open scoped Real

namespace TensorWightman.QFT.Forward
open Profile Tube Multi JointVacuum EuclideanStates NormalFamily
open Lists (Cut)
open ComponentData (embed)

variable {l n m : ℕ} {I : Type} {L : Filter I}
    {F : I → ComplexPoints l → ℂ} {G : ComplexPoints l → ℂ}

def windows (C : Cut n m l) (V : Window n) (W : Window m) : Set (ComplexPoints l) :=
  {z | ∃ (q : V.Nodes) (p : W.Nodes), z = reflectedPoint C (embed q.val) (embed p.val)}

theorem windows_determine (C : Cut n m l) (V : Window n) (W : Window m) :
    Determines (domain (afterFirst l)) (windows C V W) := by
  constructor
  · rintro _ ⟨q,p,rfl⟩
    exact reflected_mem C (V.inside q.property) (W.inside p.property)
  intro G H h k he
  exact windows_unique C V W h k (fun q hq p hp => he ⟨⟨q,hq⟩,⟨p,hp⟩,rfl⟩)

variable [L.NeBot]

theorem window_limit (C : Cut n m l) (V : Window n) (W : Window m)
    (hd : ∀ i, DifferentiableOn ℂ (F i) (domain (afterFirst l)))
    (hb : Bounds F L (domain (afterFirst l)))
    (hg : DifferentiableOn ℂ G (domain (afterFirst l)))
    (h : ∀ z ∈ windows C V W, Tendsto (fun i => F i z) L (𝓝 (G z))) :
    TendstoLocallyUniformlyOn F G L (domain (afterFirst l)) ∧
      TendstoLocallyUniformlyOn (fun i => fderiv ℂ (F i)) (fderiv ℂ G) L (domain (afterFirst l)) := by
  have ht := hb.vitali (domain_open _) hd (windows_determine C V W) hg h
  exact ⟨ht,(derivative_limit (domain_open _) hd ht).2⟩

theorem window_limit_iff (C : Cut n m l) (V : Window n) (W : Window m)
    (hd : ∀ i, DifferentiableOn ℂ (F i) (domain (afterFirst l))) :
    (∃ G, DifferentiableOn ℂ G (domain (afterFirst l)) ∧
      TendstoLocallyUniformlyOn F G L (domain (afterFirst l))) ↔
    Bounds F L (domain (afterFirst l)) ∧
      ∀ z ∈ windows C V W, ∃ w, Tendsto (fun i => F i z) L (𝓝 w) :=
  vitali_iff (domain_open _) hd (windows_determine C V W)

end TensorWightman.QFT.Forward
