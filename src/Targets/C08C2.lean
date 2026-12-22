import BktEstimate.Specs.WolffRegulus
import Targets.C08C1
import BktEstimate.Impl.Applications.Wolff.Regulus.AdaptedFrame.Main

namespace Targets.C08C2

open Specs.MainStatement Specs.WolffGeometry Specs.WolffRegulus
open Classical

theorem adapted_frame :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (a b c : Line F),
      IsLine3 a → IsLine3 b → IsLine3 c → Skew a b → Skew a c → Skew b c →
      ∃ E : RegulusFrame F, Adapted E a b c :=
  Impl.Applications.Wolff.Regulus.AdaptedFrame.Main.adapted_frame

end Targets.C08C2
