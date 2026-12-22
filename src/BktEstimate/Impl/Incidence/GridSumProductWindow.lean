import BktEstimate.Specs.MainStatement
import BktEstimate.Impl.SumProduct.Theorem1_1
import BktEstimate.Impl.Incidence.ContradictionBounds
import Mathlib.Tactic

namespace Impl.Incidence.GridSumProductWindow

/-- In a sufficiently narrow closed window about the exponent β, the
sum-product estimate gives growth strictly beyond the top of the window. -/
theorem expansion_in_power_window :
    ∀ β : ℝ, 0 < β → β < 1 →
      ∃ τ Q : ℝ, 0 < τ ∧ 1 ≤ Q ∧
        ∀ (q : ℕ) [Fact q.Prime], Q ≤ (q : ℝ) →
        ∀ W : Finset (ZMod q),
          (q : ℝ) ^ (β - τ) ≤ (W.card : ℝ) →
          (W.card : ℝ) ≤ (q : ℝ) ^ (β + τ) →
          (q : ℝ) ^ (β + τ) <
            max ((Specs.MainStatement.sumset W W).card : ℝ)
              ((Specs.MainStatement.prodset W W).card : ℝ) := by
  intro β hβ hβ1
  -- Leave room at both ends of the range in Theorem 1.1.
  let δ := min β (1 - β) / 2
  have hδ : 0 < δ := half_pos (lt_min hβ (sub_pos.mpr hβ1))
  obtain ⟨σ, c, hσ, hc, hsum⟩ := Impl.SumProduct.Theorem1_1.theorem1_1 δ hδ
  let τ := min (δ / 2) (β * σ / (2 * (2 + σ)))
  have hτ : 0 < τ := lt_min (half_pos hδ) (by positivity)
  have hsmall : τ ≤ δ / 2 := min_le_left _ _
  have hl : δ < β - τ := by
    have h : 2 * δ ≤ β := by
      unfold δ
      linarith only [min_le_left β (1 - β)]
    linarith only [h, hδ, hsmall]
  have hu : β + τ < 1 - δ := by
    have h : 2 * δ ≤ 1 - β := by
      unfold δ
      linarith only [min_le_right β (1 - β)]
    linarith only [h, hδ, hsmall]
  -- Even at the lower endpoint, half the gain βσ remains available.
  have hgap : β + τ + β * σ / 2 ≤ (β - τ) * (1 + σ) := by
    have ht : τ ≤ β * σ / (2 * (2 + σ)) := min_le_right _ _
    have hd : 0 < 2 * (2 + σ) := by positivity
    linarith only [(le_div_iff₀ hd).mp ht]
  obtain ⟨Q, hQ, hpow⟩ :=
    ContradictionBounds.eventual_mul_rpow_lt 1 c (β * σ / 2) zero_lt_one hc (by positivity)
  refine ⟨τ, Q, hτ, hQ, ?_⟩
  intro q _ hq W hlow hhigh
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have hq0 : 0 ≤ (q : ℝ) := by positivity
  have hWl := (Real.rpow_lt_rpow_of_exponent_lt hq1 hl).trans_le hlow
  have hWu := hhigh.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hq1 hu)
  calc
    (q : ℝ) ^ (β + τ) < c * (q : ℝ) ^ ((β - τ) * (1 + σ)) := by
      simpa only [one_mul] using hpow q hq _ _ hgap
    _ ≤ c * (W.card : ℝ) ^ (1 + σ) := by
      rw [Real.rpow_mul hq0]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Real.rpow_nonneg hq0 _) hlow (by positivity)) hc.le
    _ ≤ _ := by simpa only [Nat.cast_max] using hsum q W hWl hWu

end Impl.Incidence.GridSumProductWindow
