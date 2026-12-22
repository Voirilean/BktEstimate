import BktEstimate.Specs.WolffGeometry
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Impl.Applications.Wolff.BrushPopularity.PivotMoment

open Specs.MainStatement Specs.WolffGeometry
open Classical Finset

/-- Count incidences against stems, with a weight on the bristle. -/
private theorem weighted_count {F : Type} [DecidableEq F] (M T : Family F) (a b : Line F)
    (f : Line F → ℝ) :
    (∑ h ∈ M.filter (fun h => Disjoint h a ∧ Disjoint h b),
      ((hits T h).card : ℝ) * f h) =
      ∑ s ∈ T, ∑ h ∈ brush M a b s, f h := by
  simp only [hits, ← sum_boole, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  have he : ((M.filter fun h => Disjoint h a ∧ Disjoint h b).filter fun h => Meets h s)
      = brush M a b s := by
    ext h
    simp only [mem_filter, brush]
    tauto
  simp only [ite_mul, one_mul, zero_mul, ← sum_filter, he]

theorem exists_pivot :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (n D : ℝ)
      (M T : Family F) (a b : Line F),
      Scale F n D → (M.card : ℝ) ≤ D * n ^ 4 →
      n ^ 2 / D ^ 14 ≤ (T.card : ℝ) →
      (∀ s ∈ T, n ^ 3 / D ^ 7 ≤ ((brush M a b s).card : ℝ)) →
      ∃ s ∈ T, n ^ 4 / D ^ 29 ≤
        ∑ h ∈ brush M a b s, ((hits T h).card : ℝ) := by
  intro F _ _ _ n D M T a b hscale hm ht hb
  have hd : 0 < D := by linarith [hscale.loss]
  have hn : 0 < n := lt_of_lt_of_le (by positivity) hscale.room
  have ht0 : 0 < (T.card : ℝ) := lt_of_lt_of_le (by positivity) ht
  have hne : T.Nonempty := card_pos.mp (by exact_mod_cast ht0)
  let H := M.filter fun h => Disjoint h a ∧ Disjoint h b
  let w := fun h => ((hits T h).card : ℝ)
  let R := fun s => ∑ h ∈ brush M a b s, w h
  obtain ⟨s, hs, hmax⟩ := exists_max_image T R hne
  refine ⟨s, hs, ?_⟩
  have hfirst : (T.card : ℝ) * (n ^ 3 / D ^ 7) ≤ ∑ h ∈ H, w h := by
    calc
      _ = ∑ _t ∈ T, n ^ 3 / D ^ 7 := by simp
      _ ≤ ∑ t ∈ T, ((brush M a b t).card : ℝ) := sum_le_sum hb
      _ = _ := by simpa [H, w] using (weighted_count M T a b (fun _ => 1)).symm
  have hsecond : (∑ h ∈ H, w h ^ 2) ≤ (T.card : ℝ) * R s := by
    calc
      _ = ∑ t ∈ T, R t := by
        simpa only [sq, H, R, w] using weighted_count M T a b w
      _ ≤ ∑ _t ∈ T, R s := sum_le_sum hmax
      _ = _ := by simp
  have hsize : (H.card : ℝ) ≤ D * n ^ 4 :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans hm
  refine le_of_mul_le_mul_left (a := D * n ^ 4 * T.card) ?_ (by positivity)
  calc
    _ = (T.card : ℝ) * (n ^ 3 / D ^ 7) ^ 2 * (n ^ 2 / D ^ 14) := by
      field_simp
      ring
    _ ≤ (T.card : ℝ) * (n ^ 3 / D ^ 7) ^ 2 * T.card :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = ((T.card : ℝ) * (n ^ 3 / D ^ 7)) ^ 2 := by ring
    _ ≤ (∑ h ∈ H, w h) ^ 2 := pow_le_pow_left₀ (by positivity) hfirst 2
    _ ≤ (H.card : ℝ) * ∑ h ∈ H, w h ^ 2 := by
      simpa using sum_mul_sq_le_sq_mul_sq H (fun _ => (1 : ℝ)) w
    _ ≤ D * n ^ 4 * ((T.card : ℝ) * R s) :=
      mul_le_mul hsize hsecond (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

end Impl.Applications.Wolff.BrushPopularity.PivotMoment
