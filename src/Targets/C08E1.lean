import BktEstimate.Specs.WolffGeometry
import Targets.C08A
import BktEstimate.Impl.Applications.Wolff.SeparatedIntersections

namespace Targets.C08E1

open Specs.MainStatement Specs.WolffGeometry
open Classical

theorem many_separated_pairs :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (n D : ℝ) (M : Family F),
      Scale F n D → Core M n D →
      ∀ s ∈ M, n ^ 6 / (8 * D ^ 12) ≤
        (((M ×ˢ M).filter fun ab => ab.1 ≠ ab.2 ∧
          ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x ∈ ab.1 ∧ y ∈ ab.2).card : ℝ) :=
  Impl.Applications.Wolff.SeparatedIntersections.many_separated_pairs

end Targets.C08E1
