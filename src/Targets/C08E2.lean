import BktEstimate.Specs.WolffGeometry
import Targets.C08A
import BktEstimate.Impl.Applications.Wolff.PlaneExclusion

namespace Targets.C08E2

open Specs.MainStatement Specs.WolffGeometry
open Classical

theorem skew_of_separated_stems :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (n D : ℝ) (M : Family F),
      Scale F n D → Lines M → PlaneBound M (n * D ^ 13) →
      ∀ a ∈ M, ∀ b ∈ M, ∀ U ⊆ M,
        n ^ 2 / D ^ 14 ≤ (U.card : ℝ) →
        (∀ s ∈ U, a ≠ b ∧ ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x ∈ a ∧ y ∈ b) →
        Skew a b ∧ ∃ T ⊆ U, (∀ s ∈ T, Joins a b s) ∧
          n ^ 2 / D ^ 14 ≤ (T.card : ℝ) ∧ T.card ≤ Fintype.card F :=
  Impl.Applications.Wolff.PlaneExclusion.skew_of_separated_stems

end Targets.C08E2
