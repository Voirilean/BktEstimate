import BktEstimate.Specs.MainStatement
import Targets.C01
import Targets.C02
import Targets.C04
import BktEstimate.Impl.Incidence.GridPopularSlice
import BktEstimate.Impl.Incidence.GridPopularSlope
import BktEstimate.Impl.Incidence.GridAdditiveSumset
import BktEstimate.Impl.Incidence.GridMultiplicativeProduct
import BktEstimate.Impl.Incidence.GridSumProductContradiction

namespace Targets.C06A5S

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
              c₁ * ((q : ℝ) ^ α) ^ ((3 : ℝ) / 2 - K_exp * ε) :=
  Impl.Incidence.GridSumProductContradiction.grid_collinearity_contradiction

end Targets.C06A5S
