import BktEstimate.Impl.Incidence.GridPowerSaving

namespace Impl.Incidence.GridSumProductContradiction

/-- The grid estimate in the scale N = q^α of BKT (15), with one threshold
valid for every error parameter in the prescribed interval. -/
theorem grid_collinearity_contradiction :
    ∀ (α K_exp c₁ C₁ : ℝ),
      0 < α → α < 2 → 0 < K_exp → 0 < c₁ → 0 < C₁ →
      ∃ (ε₀ Q₀ : ℝ), 0 < ε₀ ∧ 0 < Q₀ ∧
        ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
        ∀ (q : ℕ) [Fact q.Prime], Q₀ ≤ (q : ℝ) →
        ∀ (A B : Finset (ZMod q)),
          (A.card : ℝ) ≤ C₁ * ((q : ℝ) ^ α) ^ ((1 : ℝ) / 2 + K_exp * ε) →
          (B.card : ℝ) ≤ C₁ * ((q : ℝ) ^ α) ^ ((1 : ℝ) / 2 + K_exp * ε) →
          (((B ×ˢ A ×ˢ A).filter (fun p =>
            p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ (1 - p.1) * p.2.1 + p.1 * p.2.2 ∈ A)).card : ℝ) <
              c₁ * ((q : ℝ) ^ α) ^ ((3 : ℝ) / 2 - K_exp * ε) := by
  intro α K_exp c₁ C₁ hα hα2 hK hc hC
  obtain ⟨η, Q, hη, hQ, saving⟩ :=
    Impl.Incidence.GridPowerSaving.grid_power_saving (α / 2) (half_pos hα) (by linarith only [hα2])
  -- Reserve half the saving for the constants in the two comparisons.
  obtain ⟨U, _, upper⟩ :=
    ContradictionBounds.eventual_mul_rpow_lt C₁ 1 (η / 2) hC zero_lt_one (half_pos hη)
  obtain ⟨V, _, lower⟩ :=
    ContradictionBounds.eventual_mul_rpow_lt 1 c₁ (η / 2) zero_lt_one hc (half_pos hη)
  refine ⟨(η / 2) / (α * K_exp), max Q (max U V),
    div_pos (half_pos hη) (mul_pos hα hK),
    (zero_lt_one.trans_le hQ).trans_le (le_max_left _ _), ?_⟩
  intro ε _ hε q _ hq A B hA hB
  obtain ⟨hqQ, hqUV⟩ := max_le_iff.mp hq
  obtain ⟨hqU, hqV⟩ := max_le_iff.mp hqUV
  have hq0 : 0 ≤ (q : ℝ) := by positivity
  have hloss := (le_div_iff₀ (mul_pos hα hK)).mp hε
  have hsize : C₁ * ((q : ℝ) ^ α) ^ ((1 : ℝ) / 2 + K_exp * ε) <
      (q : ℝ) ^ (α / 2 + η) := by
    rw [← Real.rpow_mul hq0]
    simpa only [one_mul] using upper q hqU (α * (1 / 2 + K_exp * ε)) (α / 2 + η)
      (by linarith only [hloss])
  have hcount : (q : ℝ) ^ (3 * (α / 2) - η) <
      c₁ * ((q : ℝ) ^ α) ^ ((3 : ℝ) / 2 - K_exp * ε) := by
    rw [← Real.rpow_mul hq0]
    simpa only [one_mul] using lower q hqV (3 * (α / 2) - η) (α * (3 / 2 - K_exp * ε))
      (by linarith only [hloss])
  exact (saving q hqQ A B (hA.trans hsize.le) (hB.trans hsize.le)).trans hcount

end Impl.Incidence.GridSumProductContradiction
