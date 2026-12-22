import BktEstimate.Specs.WolffGeometry
import Targets.C08A
import BktEstimate.Impl.Applications.Wolff.Hairbrush.OffStemIncidences

namespace Targets.C08F2

open Specs.MainStatement Specs.WolffGeometry
open Classical

theorem off_stem_bound :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (s : Line F) (H : Family F) (P : Finset (Point F)) (B : ℝ),
      IsLine3 s → Lines H → PlaneBound H B → 0 ≤ B →
      (∀ l ∈ H, l ≠ s ∧ Meets l s ∧ l ⊆ P) →
        (H.card : ℝ) * ((Fintype.card F : ℝ) - 1) ^ 2 ≤
          (P.card : ℝ) * ((Fintype.card F : ℝ) - 1 + B) :=
  Impl.Applications.Wolff.Hairbrush.OffStemIncidences.off_stem_bound

end Targets.C08F2
