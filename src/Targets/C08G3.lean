import BktEstimate.Specs.WolffGeometry
import BktEstimate.Impl.Applications.Wolff.BrushPopularity.PopularBristles

namespace Targets.C08G3

open Specs.MainStatement Specs.WolffGeometry
open Classical
open scoped BigOperators

theorem popular_bristles :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (n D : ℝ)
      (M S : Family F) (a b s : Line F),
      Scale F n D → Lines M → TripleBound M (n * D ^ 13) →
      IsLine3 a → IsLine3 b → Disjoint a b →
      S ⊆ M → (∀ t ∈ S, Joins a b t) →
      ((brush M a b s).card : ℝ) ≤ n ^ 3 * D ^ 3 →
      n ^ 4 / D ^ 30 ≤ (∑ h ∈ brush M a b s, ((hits S h).card : ℝ)) →
      ∃ H ⊆ brush M a b s, n ^ 3 / D ^ 44 ≤ (H.card : ℝ) ∧
        ∀ h ∈ H, n / D ^ 34 ≤ ((hits S h).card : ℝ) ∧ 2 ≤ (hits S h).card :=
  Impl.Applications.Wolff.BrushPopularity.PopularBristles.popular_bristles

end Targets.C08G3
