import BktEstimate.Specs.MainStatement
import Targets.C04
import Targets.C06A5Q
import BktEstimate.Impl.Incidence.GridSumProductWindow

namespace Targets.C06A5SW

theorem expansion_in_power_window :
    ∀ β : ℝ, 0 < β → β < 1 →
      ∃ τ Q : ℝ, 0 < τ ∧ 1 ≤ Q ∧
        ∀ (q : ℕ) [Fact q.Prime], Q ≤ (q : ℝ) →
        ∀ W : Finset (ZMod q),
          (q : ℝ) ^ (β - τ) ≤ (W.card : ℝ) →
          (W.card : ℝ) ≤ (q : ℝ) ^ (β + τ) →
          (q : ℝ) ^ (β + τ) <
            max ((Specs.MainStatement.sumset W W).card : ℝ)
              ((Specs.MainStatement.prodset W W).card : ℝ) :=
  Impl.Incidence.GridSumProductWindow.expansion_in_power_window

end Targets.C06A5SW
