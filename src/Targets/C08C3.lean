import BktEstimate.Specs.WolffRegulus
import Targets.C08A
import BktEstimate.Impl.Applications.Wolff.Regulus.QuadraticSections.Main

namespace Targets.C08C3

open Specs.MainStatement Specs.WolffGeometry Specs.WolffRegulus
open Classical

theorem regulus_secants :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (E : RegulusFrame F) (l : Line F),
      IsLine3 l → ¬ l ⊆ regulus E → (l ∩ regulus E).card ≤ 2 :=
  Impl.Applications.Wolff.Regulus.QuadraticSections.Main.regulus_secants

theorem regulus_transversals :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (E : RegulusFrame F) (a b c : Line F),
      Adapted E a b c → Disjoint a b → Disjoint a c → Disjoint b c →
      ∀ l : Line F, IsLine3 l → Joins a b l → Meets l c → l ⊆ regulus E :=
  Impl.Applications.Wolff.Regulus.QuadraticSections.Main.regulus_transversals

end Targets.C08C3
