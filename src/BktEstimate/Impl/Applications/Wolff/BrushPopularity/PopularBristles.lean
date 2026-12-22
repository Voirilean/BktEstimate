import BktEstimate.Specs.WolffGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Impl.Applications.Wolff.BrushPopularity.PopularBristles

open Specs.MainStatement Specs.WolffGeometry
open Classical
open scoped BigOperators

theorem popular_bristles :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (n D : ℝ)
      (M S : Family F) (a b s : Line F),
      Scale F n D → Lines M → TripleBound M (n * D ^ 13) →
      IsLine3 a → IsLine3 b → Disjoint a b →
      S ⊆ M → (∀ t ∈ S, Joins a b t) →
      ((brush M a b s).card : ℝ) ≤ n ^ 3 * D ^ 3 →
      n ^ 4 / D ^ 30 ≤ (∑ h ∈ brush M a b s, ((hits S h).card : ℝ)) →
      ∃ H ⊆ brush M a b s, n ^ 3 / D ^ 44 ≤ (H.card : ℝ) ∧
        ∀ h ∈ H, n / D ^ 34 ≤ ((hits S h).card : ℝ) ∧ 2 ≤ (hits S h).card := by
  intro F _ _ _ n D M S a b s hscale hlines htriple ha hb hab hS hjoin hsize hmass
  have hD : 2 ≤ D := by linarith [hscale.loss]
  have hd : 0 < D := by linarith
  have hn : 0 < n := lt_of_lt_of_le (by positivity) hscale.room
  let B := brush M a b s
  let good := fun h : Line F => n / D ^ 34 ≤ ((hits S h).card : ℝ)
  let H := B.filter good
  -- Every stem hit by h meets the three pairwise disjoint lines a, b and h.
  have hcap (h : Line F) (hh : h ∈ B) : ((hits S h).card : ℝ) ≤ n * D ^ 13 := by
    obtain ⟨hm, _, hda, hdb⟩ := Finset.mem_filter.mp hh
    refine htriple a b h ha hb (hlines h hm) hab hda.symm hdb.symm (hits S h)
      (fun t ht => hS (Finset.mem_filter.mp ht).1) ?_
    intro t ht
    obtain ⟨htS, p, hp, hpt⟩ := Finset.mem_filter.mp ht
    exact ⟨hjoin t htS, p, hpt, hp⟩
  refine ⟨H, Finset.filter_subset _ _, ?_, ?_⟩
  · -- Charge a baseline to the entire brush and the cap only to popular bristles.
    have hsum : n ^ 4 / D ^ 30 ≤
        n ^ 3 * D ^ 3 * (n / D ^ 34) + (H.card : ℝ) * (n * D ^ 13) := by
      calc
        _ ≤ ∑ h ∈ B, ((hits S h).card : ℝ) := hmass
        _ ≤ ∑ h ∈ B, (n / D ^ 34 + if good h then n * D ^ 13 else 0) := by
          apply Finset.sum_le_sum
          intro h hh
          split
          · exact le_trans (hcap h hh) (le_add_of_nonneg_left (by positivity))
          · rename_i hbad
            rw [add_zero]
            exact le_of_not_ge hbad
        _ = (B.card : ℝ) * (n / D ^ 34) + (H.card : ℝ) * (n * D ^ 13) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter]
          simp [H]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hsize (by positivity)) le_rfl
    apply le_of_mul_le_mul_right _ (show 0 < n * D ^ 13 by positivity)
    refine le_of_add_le_add_left (a := n ^ 3 * D ^ 3 * (n / D ^ 34)) ?_
    calc
      _ = 2 * (n ^ 4 / D ^ 31) := by field_simp; ring
      _ ≤ D * (n ^ 4 / D ^ 31) := mul_le_mul_of_nonneg_right hD (by positivity)
      _ = n ^ 4 / D ^ 30 := by field_simp; ring
      _ ≤ _ := hsum
  · have htwo : (2 : ℝ) ≤ n / D ^ 34 := by
      apply (le_div_iff₀ (by positivity : 0 < D ^ 34)).2
      calc
        _ ≤ D * D ^ 34 := mul_le_mul_of_nonneg_right hD (by positivity)
        _ = D ^ 35 := by ring
        _ ≤ D ^ 80 := pow_le_pow_right₀ (by linarith : 1 ≤ D) (by decide)
        _ ≤ n := hscale.room
    intro h hh
    have hgood : n / D ^ 34 ≤ ((hits S h).card : ℝ) := (Finset.mem_filter.mp hh).2
    exact ⟨hgood, by exact_mod_cast htwo.trans hgood⟩

end Impl.Applications.Wolff.BrushPopularity.PopularBristles
