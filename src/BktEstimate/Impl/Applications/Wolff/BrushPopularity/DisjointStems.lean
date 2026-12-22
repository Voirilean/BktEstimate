import BktEstimate.Specs.WolffGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Impl.Applications.Wolff.BrushPopularity.DisjointStems

open Specs.WolffGeometry
open Classical

/-- Rewrite the bristle-wise sum as the number of ordered stem-bristle pairs. -/
private theorem sum_hits {F : Type} [DecidableEq F] (T H : Family F) :
    (∑ h ∈ H, ((hits T h).card : ℝ)) =
      (((T ×ˢ H).filter fun p => Meets p.2 p.1).card : ℝ) := by
  simp only [hits, ← Finset.sum_boole, Finset.sum_product]
  exact Finset.sum_comm

/-- Each discarded pair lies over the pivot itself or is an off-diagonal bad pair. -/
private theorem discard_bound {F : Type} [DecidableEq F] (M T : Family F)
    (a b s : Line F) :
    (∑ h ∈ brush M a b s, ((hits T h).card : ℝ)) ≤
      (∑ h ∈ brush M a b s, ((hits (T.filter fun t => Disjoint t s) h).card : ℝ)) +
        (brush M a b s).card + (badPairs M T a b s).card := by
  let H := brush M a b s
  let pairs (U : Family F) := (U ×ˢ H).filter fun p => Meets p.2 p.1
  let S := T.filter fun t => Disjoint t s
  let diag := ({s} : Family F) ×ˢ H
  have cover : pairs T ⊆ (pairs S ∪ diag) ∪ badPairs M T a b s := by
    rintro ⟨t, h⟩ hth
    obtain ⟨htH, hm⟩ := Finset.mem_filter.mp hth
    obtain ⟨ht, hh⟩ := Finset.mem_product.mp htH
    by_cases hd : Disjoint t s
    · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨ht, hd⟩, hh⟩, hm⟩))))
    by_cases he : t = s
    · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr
        (Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr he, hh⟩))))
    exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨ht, hh⟩, he, hd, hm⟩))
  have hd : diag.card = H.card := by simp [diag]
  have hc : (pairs T).card ≤ (pairs S).card + H.card + (badPairs M T a b s).card := by
    calc
      _ ≤ ((pairs S ∪ diag) ∪ badPairs M T a b s).card := Finset.card_le_card cover
      _ ≤ (pairs S ∪ diag).card + (badPairs M T a b s).card := Finset.card_union_le _ _
      _ ≤ (pairs S).card + diag.card + (badPairs M T a b s).card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ = _ := by rw [hd]
  rw [sum_hits, sum_hits]
  exact_mod_cast hc

/-- Both losses are controlled by the slack from increasing the loss exponent by one. -/
private theorem absorb {n D : ℝ} (hD : 64 ≤ D) (hn : D ^ 80 ≤ n) :
    n ^ 4 / D ^ 30 + n ^ 3 * D ^ 3 + 2 * (n * D ^ 13) ^ 2 ≤ n ^ 4 / D ^ 29 := by
  have hd : 0 < D := by linarith
  have hd1 : 1 ≤ D := by linarith
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have h₁ : (n * D ^ 13) ^ 2 ≤ n ^ 3 * D ^ 3 := by
    have h : D ^ 23 ≤ n := (pow_le_pow_right₀ hd1 (by decide : 23 ≤ 80)).trans hn
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ n ^ 2 * D ^ 3 by positivity)]
  have h₂ : n ^ 3 * D ^ 3 ≤ n ^ 4 / D ^ 30 := by
    apply (le_div_iff₀ (by positivity)).2
    have h : D ^ 33 ≤ n := (pow_le_pow_right₀ hd1 (by decide : 33 ≤ 80)).trans hn
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ n ^ 3 by positivity)]
  have h₃ : 4 * (n ^ 4 / D ^ 30) ≤ n ^ 4 / D ^ 29 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (show 4 ≤ D by linarith)
      (show 0 ≤ n ^ 4 * D ^ 29 by positivity)]
  linarith only [h₁, h₂, h₃]

theorem retain_disjoint_stems :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (n D : ℝ)
      (M T : Family F) (a b s : Line F),
      Scale F n D → ((brush M a b s).card : ℝ) ≤ n ^ 3 * D ^ 3 →
      ((badPairs M T a b s).card : ℝ) ≤ 2 * (n * D ^ 13) ^ 2 →
      n ^ 4 / D ^ 29 ≤ (∑ h ∈ brush M a b s, ((hits T h).card : ℝ)) →
      ∃ S ⊆ T, (∀ t ∈ S, Disjoint t s) ∧
        n ^ 4 / D ^ 30 ≤ (∑ h ∈ brush M a b s, ((hits S h).card : ℝ)) := by
  intro F _ _ _ n D M T a b s sc hbrush hbad htotal
  refine ⟨T.filter fun t => Disjoint t s, Finset.filter_subset _ _,
    fun _ ht => (Finset.mem_filter.mp ht).2, ?_⟩
  linarith only [absorb sc.loss sc.room, htotal, discard_bound M T a b s, hbrush, hbad]

end Impl.Applications.Wolff.BrushPopularity.DisjointStems
