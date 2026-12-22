import BktEstimate.Specs.WolffGeometry
import BktEstimate.Impl.Applications.Wolff.BrushPopularity.PivotMoment

namespace Targets.C08G1

open Specs.MainStatement Specs.WolffGeometry
open Classical
open scoped BigOperators

theorem exists_pivot :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (n D : ℝ)
      (M T : Family F) (a b : Line F),
      Scale F n D → (M.card : ℝ) ≤ D * n ^ 4 →
      n ^ 2 / D ^ 14 ≤ (T.card : ℝ) →
      (∀ s ∈ T, n ^ 3 / D ^ 7 ≤ ((brush M a b s).card : ℝ)) →
      ∃ s ∈ T, n ^ 4 / D ^ 29 ≤
        ∑ h ∈ brush M a b s, ((hits T h).card : ℝ) :=
  Impl.Applications.Wolff.BrushPopularity.PivotMoment.exists_pivot

end Targets.C08G1
