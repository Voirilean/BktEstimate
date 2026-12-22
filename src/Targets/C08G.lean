import BktEstimate.Specs.WolffGeometry
import Targets.C08E
import Targets.C08F
import BktEstimate.Impl.Applications.Wolff.BrushPopularity.Main

namespace Targets.C08G

open Specs.MainStatement Specs.WolffGeometry
open Classical

theorem popular_chart :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (n D : ℝ) (M : Family F),
      Scale F n D → Core M n D →
      PlaneBound M (n * D ^ 13) → TripleBound M (n * D ^ 13) →
      ∀ P : Finset (Point F), (P.card : ℝ) ≤ D * n ^ 5 → (∀ l ∈ M, l ⊆ P) →
        ∃ (a b s : Line F) (S H : Family F),
          IsLine3 a ∧ IsLine3 b ∧ IsLine3 s ∧ Skew a b ∧ Joins a b s ∧
          Chart a b s S H ∧ TripleBound H (n * D ^ 13) ∧
          S.card ≤ Fintype.card F ∧ n ^ 3 / D ^ 44 ≤ (H.card : ℝ) ∧
          ∀ h ∈ H, n / D ^ 34 ≤ ((hits S h).card : ℝ) :=
  Impl.Applications.Wolff.BrushPopularity.Main.popular_chart

end Targets.C08G
