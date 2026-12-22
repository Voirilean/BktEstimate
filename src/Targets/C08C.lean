import BktEstimate.Specs.WolffGeometry
import Targets.C08A
import BktEstimate.Impl.Applications.Wolff.TransversalSurface.Main

namespace Targets.C08C

open Specs.MainStatement Specs.WolffGeometry
open Classical

theorem transversal_surface :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (K : ℝ) (M : Family F),
      3 ≤ Fintype.card F → 1 ≤ K → Lines M →
      PlaneBound M (K * (Fintype.card F : ℝ)) →
      ∀ a b c : Line F, IsLine3 a → IsLine3 b → IsLine3 c →
        Disjoint a b → Disjoint a c → Disjoint b c →
        ∃ S : Finset (Point F),
          (∀ l : Line F, IsLine3 l → Joins a b l → Meets l c → l ⊆ S) ∧
          (∀ l : Line F, IsLine3 l → ¬ l ⊆ S → (l ∩ S).card ≤ 2) ∧
          ((M.filter fun l => l ⊆ S).card : ℝ) ≤ 4 * K * (Fintype.card F : ℝ) :=
  Impl.Applications.Wolff.TransversalSurface.Main.transversal_surface

end Targets.C08C
