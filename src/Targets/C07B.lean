import BktEstimate.Specs.MainStatement
import Targets.C06B
import BktEstimate.Impl.Applications.Distance.PerpendicularBisectors

namespace Targets.C07B

open Specs.MainStatement

theorem bisector_incidence_embedding :
    ∀ (p : ℕ) [Fact p.Prime], p % 4 = 3 →
      ∀ u : ZMod p × ZMod p,
        ∃ (ι : ZMod p × ZMod p → ProjPoint (ZMod p))
          (ℓ : ZMod p × ZMod p → ProjLine (ZMod p)),
          Function.Injective ι ∧ Set.InjOn ℓ {a | a ≠ u} ∧
          ∀ x a : ZMod p × ZMod p, a ≠ u →
            (projIncident (ι x) (ℓ a) ↔ sqDist x a = sqDist x u) :=
  Impl.Applications.Distance.PerpendicularBisectors.bisector_incidence_embedding

end Targets.C07B
