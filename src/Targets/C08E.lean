import BktEstimate.Specs.WolffGeometry
import Targets.C08A
import BktEstimate.Impl.Applications.Wolff.SkewStems.Main

namespace Targets.C08E

open Specs.MainStatement Specs.WolffGeometry
open Classical

theorem skew_stems :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (n D : ℝ) (M : Family F),
      Scale F n D → Core M n D →
      PlaneBound M (n * D ^ 13) →
      ∃ a ∈ M, ∃ b ∈ M, ∃ T ⊆ M,
        Skew a b ∧ (∀ s ∈ T, Joins a b s) ∧
        n ^ 2 / D ^ 14 ≤ (T.card : ℝ) ∧ T.card ≤ Fintype.card F :=
  Impl.Applications.Wolff.SkewStems.Main.skew_stems

end Targets.C08E
