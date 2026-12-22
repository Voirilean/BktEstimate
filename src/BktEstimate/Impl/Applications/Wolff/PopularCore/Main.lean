import BktEstimate.Specs.WolffGeometry
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Impl.Applications.Wolff.PopularCore.Main

open Specs.WolffGeometry
open Finset

variable {α : Type} [DecidableEq α]

/-- Count the incidences of a subgraph by rows, or by columns. -/
private theorem double_count (M : Finset (Finset α)) (X : Finset α) :
    (∑ l ∈ M, ((X.filter fun p => p ∈ l).card : ℝ)) =
      ∑ p ∈ X, ((M.filter fun l => p ∈ l).card : ℝ) := by
  simp only [← Finset.sum_boole]
  exact Finset.sum_comm

/-- In a maximal penalized sum, deleting an entry cannot save more than its value. -/
private theorem deletion_bound {β : Type} [DecidableEq β] (S : Finset β)
    (f : β → ℝ) (a : ℝ) (x : β) (hx : x ∈ S)
    (h : (∑ y ∈ S.erase x, f y) - ((S.erase x).card : ℝ) * a ≤
      (∑ y ∈ S, f y) - (S.card : ℝ) * a) :
    a ≤ f x := by
  have hcard : ((S.erase x).card : ℝ) + 1 = S.card := by
    exact_mod_cast Finset.card_erase_add_one hx
  rw [← Finset.sum_erase_add _ f hx, ← hcard, add_mul, one_mul] at h
  linarith only [h]

theorem popular_core :
    ∀ {α : Type} [DecidableEq α] (n D : ℝ) (L : Finset (Finset α)) (P : Finset α),
      0 < n → 64 ≤ D →
      n ^ 4 / D ≤ (L.card : ℝ) → (L.card : ℝ) ≤ D * n ^ 4 →
      (P.card : ℝ) ≤ D * n ^ 5 →
      (∀ l ∈ L, (l.card : ℝ) = n ^ 2 ∧ l ⊆ P) →
      ∃ M ⊆ L, M.Nonempty ∧ Rich M n D := by
  intro α inst n D L P hn hD hlo hhi hP hlines
  classical
  have hD0 : 0 < D := by linarith
  let a := n ^ 2 / D ^ 3
  let b := n / D ^ 3
  let score (M : Finset (Finset α)) (X : Finset α) : ℝ :=
    (∑ l ∈ M, ((X.filter fun p => p ∈ l).card : ℝ)) - M.card * a - X.card * b
  have hstart : 0 < score L P := by
    have hsum : (∑ l ∈ L, ((P.filter fun p => p ∈ l).card : ℝ)) =
        (L.card : ℝ) * n ^ 2 := by
      calc
        _ = ∑ _l ∈ L, n ^ 2 := by
          refine Finset.sum_congr rfl ?_
          intro l hl
          have heq : (P.filter fun p => p ∈ l) = l := by
            ext p
            exact Finset.mem_filter.trans (and_iff_right_of_imp (fun h => (hlines l hl).2 h))
          rw [heq, (hlines l hl).1]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcost : (L.card : ℝ) * a + (P.card : ℝ) * b < (L.card : ℝ) * n ^ 2 := by
      calc
        _ ≤ D * n ^ 4 * a + D * n ^ 5 * b :=
          add_le_add (mul_le_mul_of_nonneg_right hhi (by dsimp [a]; positivity))
            (mul_le_mul_of_nonneg_right hP (by dsimp [b]; positivity))
        _ = 2 * (n ^ 6 / D ^ 2) := by dsimp [a, b]; field_simp; ring
        _ < D * (n ^ 6 / D ^ 2) :=
          mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = n ^ 4 / D * n ^ 2 := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hlo (by positivity)
    dsimp only [score]
    rw [hsum]
    linarith only [hcost]
  have hmem : (L, P) ∈ L.powerset ×ˢ P.powerset := by simp
  obtain ⟨⟨M, X⟩, hMX, hmax⟩ := Finset.exists_max_image (L.powerset ×ˢ P.powerset)
    (fun u => score u.1 u.2) ⟨_, hmem⟩
  simp only [Finset.mem_product, Finset.mem_powerset] at hMX
  have hm (U : Finset (Finset α)) (Y : Finset α) (hu : U ⊆ M) (hy : Y ⊆ X) :
      score U Y ≤ score M X :=
    hmax (U, Y) (Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (hu.trans hMX.1),
      Finset.mem_powerset.mpr (hy.trans hMX.2)⟩)
  refine ⟨M, hMX.1, ?_, ?_⟩
  · have hpos : 0 < score M X := hstart.trans_le (hmax (L, P) hmem)
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty] at hpos
    simp [score] at hpos
    have : 0 ≤ (X.card : ℝ) * b := by dsimp [b]; positivity
    linarith
  · have hpoints (p : α) (hp : p ∈ X) : b ≤ ((M.filter fun l => p ∈ l).card : ℝ) := by
      apply deletion_bound X (fun y => ((M.filter fun l => y ∈ l).card : ℝ)) b p hp
      have h := hm M (X.erase p) (Finset.Subset.refl _) (Finset.erase_subset _ _)
      dsimp only [score] at h
      rw [double_count, double_count M X] at h
      linarith only [h]
    intro l hl
    have hline : a ≤ ((X.filter fun p => p ∈ l).card : ℝ) := by
      apply deletion_bound M (fun k => ((X.filter fun p => p ∈ k).card : ℝ)) a l hl
      exact (sub_le_sub_iff_right ((X.card : ℝ) * b)).mp
        (hm (M.erase l) X (Finset.erase_subset _ _) (Finset.Subset.refl _))
    refine hline.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
    intro p hp
    obtain ⟨hx, hlp⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hlp, hpoints p hx⟩

end Impl.Applications.Wolff.PopularCore.Main
