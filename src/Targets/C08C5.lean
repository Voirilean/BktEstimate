import BktEstimate.Specs.WolffRegulus
import Targets.C08A
import BktEstimate.Impl.Applications.Wolff.Regulus.RulingCount.Main

namespace Targets.C08C5

open Specs.MainStatement Specs.WolffGeometry Specs.WolffRegulus
open Classical

theorem ruling_count :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (E : RegulusFrame F) (M : Family F),
      Lines M → (∀ l ∈ M, ∃ i : RulingIndex F, InRuling E l i) →
      M.card ≤ 2 * (Fintype.card F + 1) :=
  Impl.Applications.Wolff.Regulus.RulingCount.Main.ruling_count

end Targets.C08C5
