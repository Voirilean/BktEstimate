import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import BktEstimate.Impl.Incidence.ContradictionBounds

namespace Targets.C06A5Q

theorem eventual_rpow_bound :
    ∀ (K a : ℝ), 0 < K → 0 < a →
      ∃ Q : ℝ, 0 < Q ∧ ∀ x : ℝ, Q ≤ x → K ≤ x ^ a :=
  Impl.Incidence.ContradictionBounds.eventual_rpow_bound

end Targets.C06A5Q
