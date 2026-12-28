module

public import TensorWightman.TimeFirst
public import TensorWightman.Energy

@[expose] public section

/-!
# Time orientation from a single matrix entry

For a real invertible map preserving the metric, the time component
of the image of the time unit selects the future cone. We use a
timelike linear combination to rule out a change of sign.
-/

noncomputable section
open Set Function
open scoped Real InnerProductSpace

namespace TensorWightman.QFT.Scalar.TimeFirst
open Profile

def timeUnit : H4 := WithLp.toLp 2 ![0,0,0,1]

lemma square_unit : Last.square timeUnit = 1 := by
  norm_num [Last.square,Last.magnitude,timeUnit]

lemma unit_future : timeUnit ∈ Last.futureSet := by
  rw [Last.mem_future,square_unit]
  exact ⟨zero_le_one,zero_le_one⟩

lemma timelike_sum (a b : ℝ) (ha : 0 < a) (hb : 0 < b) {p : H4}
    (hp : p ∈ Last.futureSet) : 0 < Last.square (a • timeUnit + b • p) := by
  obtain ⟨ht,hq⟩ := (Last.mem_future p).mp hp
  have hs : Last.spatial (a • timeUnit + b • p) = b • Last.spatial p := by
    have hz : Last.spatial timeUnit = 0 := by
      ext j
      fin_cases j <;> rfl
    change Cluster.spaceMap _ = b • Cluster.spaceMap p
    change Cluster.spaceMap timeUnit = 0 at hz
    rw [map_add,map_smul,map_smul,hz,smul_zero,zero_add]
  rw [Last.square,hs,norm_smul,Real.norm_eq_abs,abs_of_pos hb]
  change 0 < (a * 1 + b * p 3)^2 - _
  rw [Last.square] at hq
  nlinarith [mul_nonneg (sq_nonneg b) hq,mul_nonneg (mul_nonneg ha.le hb.le) ht]

lemma preserve_future {T : Last.Endom} (hs : ∀ p, Last.square (T p) = Last.square p)
    (ht : 1 ≤ T timeUnit 3) {p : H4} (hp : p ∈ Last.futureSet) :
    T p ∈ Last.futureSet := by
  refine (Last.mem_future _).mpr ⟨?_,by rw [hs]; exact ((Last.mem_future _).mp hp).2⟩
  by_contra! hn
  let a := -(T p 3)
  let b := T timeUnit 3
  have h := timelike_sum a b (neg_pos.mpr hn) (lt_of_lt_of_le zero_lt_one ht) hp
  rw [← hs,map_add,map_smul,map_smul,Last.square] at h
  have he : (a • T timeUnit + b • T p) 3 = 0 := by
    change -(T p 3) * T timeUnit 3 + T timeUnit 3 * T p 3 = 0
    ring
  rw [he] at h
  nlinarith [sq_nonneg ‖Last.spatial (a • T timeUnit + b • T p)‖]

theorem orientation_iff {T : Last.Endom} (hi : Injective T)
    (hs : ∀ p, Last.square (T p) = Last.square p) :
    (∀ p, T p ∈ Last.futureSet ↔ p ∈ Last.futureSet) ↔ 1 ≤ T timeUnit 3 := by
  constructor
  · intro hc
    have ht := ((Last.mem_future _).mp ((hc _).mpr unit_future)).1
    have he := hs timeUnit
    rw [square_unit,Last.square] at he
    nlinarith [sq_nonneg ‖Last.spatial (T timeUnit)‖]
  intro ht p
  refine ⟨fun hp => ?_,preserve_future hs ht⟩
  obtain ⟨ha,hb⟩ := (Last.mem_future _).mp hp
  rw [hs] at hb
  refine (Last.mem_future _).mpr ⟨?_,hb⟩
  by_contra! hn
  have hq : -p ∈ Last.futureSet := by
    refine (Last.mem_future _).mpr ⟨neg_nonneg.mpr hn.le,?_⟩
    have he : Last.spatial (-p) = -Last.spatial p := map_neg Cluster.spaceMap p
    rw [Last.square,he,norm_neg]
    change 0 ≤ (-p 3)^2 - _
    rw [neg_sq]
    exact hb
  have hd := ((Last.mem_future _).mp (preserve_future hs ht hq)).1
  rw [map_neg] at hd
  change 0 ≤ -(T p 3) at hd
  have hz := Last.zero_of_time_zero hp (le_antisymm (neg_nonneg.mp hd) ha)
  have he : p = 0 := hi (hz.trans (map_zero T).symm)
  exact (ne_of_lt hn) (by rw [he]; rfl)

end TensorWightman.QFT.Scalar.TimeFirst
