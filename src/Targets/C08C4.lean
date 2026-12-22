import BktEstimate.Specs.WolffRegulus
import Targets.C08A
import BktEstimate.Impl.Applications.Wolff.Regulus.RulingClassification.Main

namespace Targets.C08C4

open Specs.MainStatement Specs.WolffGeometry Specs.WolffRegulus
open Classical

theorem line_in_ruling :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (E : RegulusFrame F) (l : Line F),
      3 ≤ Fintype.card F → IsLine3 l → l ⊆ regulus E →
      ∃ i : RulingIndex F, InRuling E l i :=
  Impl.Applications.Wolff.Regulus.RulingClassification.Main.line_in_ruling

end Targets.C08C4
