import BktEstimate.Specs.MainStatement
import Targets.C06A5SA
import Targets.C06A5SM
import Targets.C06A5SW
import Targets.C06A5Q
import BktEstimate.Impl.Incidence.GridPowerSaving

namespace Targets.C06A5SG

theorem grid_power_saving :
    ∀ β : ℝ, 0 < β → β < 1 →
      ∃ η Q : ℝ, 0 < η ∧ 1 ≤ Q ∧
        ∀ (q : ℕ) [Fact q.Prime], Q ≤ (q : ℝ) →
        ∀ A B : Finset (ZMod q),
          (A.card : ℝ) ≤ (q : ℝ) ^ (β + η) →
          (B.card : ℝ) ≤ (q : ℝ) ^ (β + η) →
          ((Impl.Incidence.GridPopularSlice.collinearTriples A B).card : ℝ) <
            (q : ℝ) ^ (3 * β - η) :=
  Impl.Incidence.GridPowerSaving.grid_power_saving

end Targets.C06A5SG
