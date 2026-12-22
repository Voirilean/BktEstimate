import BktEstimate.Specs.WolffGeometry
import Targets.C08A
import BktEstimate.Impl.Applications.Wolff.Hairbrush.RefinedLowerCount

namespace Targets.C08F1

open Specs.MainStatement Specs.WolffGeometry
open Classical

theorem refined_lower_count :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (n D : ℝ) (M : Family F),
      Scale F n D → Core M n D →
      ∀ a ∈ M, ∀ b ∈ M, Skew a b → ∀ s ∈ M, Joins a b s →
        (n ^ 2 / D ^ 3 - 2) * (n / D ^ 3 - 1) ≤
          ((brush M a b s).card : ℝ) + 2 * (D * n ^ 2) :=
  Impl.Applications.Wolff.Hairbrush.RefinedLowerCount.refined_lower_count

end Targets.C08F1
