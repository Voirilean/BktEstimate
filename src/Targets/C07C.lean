import BktEstimate.Specs.MainStatement
import Targets.C07A
import Targets.C07B
import BktEstimate.Impl.Applications.Distance.DistanceIncidences

namespace Targets.C07C

open Specs.MainStatement

theorem distance_set_incidence_bound :
    ∀ (p : ℕ) [Fact p.Prime], p % 4 = 3 →
      ∀ P : Finset (ZMod p × ZMod p), P.Nonempty →
        ∃ (X : Finset (ProjPoint (ZMod p))) (L : Finset (ProjLine (ZMod p))),
          X.card = P.card ∧ L.card = P.card - 1 ∧
          P.card ^ 2 ≤ (distanceSet P).card * (P.card + projIncidences X L) :=
  Impl.Applications.Distance.DistanceIncidences.distance_set_incidence_bound

end Targets.C07C
