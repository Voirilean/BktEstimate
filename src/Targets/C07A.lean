import BktEstimate.Specs.MainStatement
import BktEstimate.Impl.Applications.Distance.PinnedCollisions

namespace Targets.C07A

open Specs.MainStatement

theorem exists_pivot_with_many_collisions :
    ∀ {F : Type} [Field F] [DecidableEq F] (P : Finset (F × F)), P.Nonempty →
      ∃ u ∈ P, P.card ^ 2 ≤ (distanceSet P).card *
        (P.card + ((P ×ˢ (P.erase u)).filter
          (fun xa => sqDist xa.1 xa.2 = sqDist xa.1 u)).card) :=
  Impl.Applications.Distance.PinnedCollisions.exists_pivot_with_many_collisions

end Targets.C07A
