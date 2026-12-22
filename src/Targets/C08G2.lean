import BktEstimate.Specs.WolffGeometry
import BktEstimate.Impl.Applications.Wolff.BrushPopularity.DisjointStems

namespace Targets.C08G2

open Specs.MainStatement Specs.WolffGeometry
open Classical
open scoped BigOperators

theorem retain_disjoint_stems :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (n D : ℝ)
      (M T : Family F) (a b s : Line F),
      Scale F n D → ((brush M a b s).card : ℝ) ≤ n ^ 3 * D ^ 3 →
      ((badPairs M T a b s).card : ℝ) ≤ 2 * (n * D ^ 13) ^ 2 →
      n ^ 4 / D ^ 29 ≤ (∑ h ∈ brush M a b s, ((hits T h).card : ℝ)) →
      ∃ S ⊆ T, (∀ t ∈ S, Disjoint t s) ∧
        n ^ 4 / D ^ 30 ≤ (∑ h ∈ brush M a b s, ((hits S h).card : ℝ)) :=
  Impl.Applications.Wolff.BrushPopularity.DisjointStems.retain_disjoint_stems

end Targets.C08G2
