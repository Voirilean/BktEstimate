import BktEstimate.Specs.WolffRegulus
import Targets.C08A
import BktEstimate.Impl.Applications.Wolff.Regulus.SkewComplements.Main

namespace Targets.C08C1

open Specs.MainStatement Specs.WolffGeometry Specs.WolffRegulus
open Classical

theorem line_lift :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (a : Line F), IsLine3 a → ∃ f : Row2 F →ₗ[F] Hom4 F, CoversLift a f :=
  Impl.Applications.Wolff.Regulus.SkewComplements.Main.line_lift

theorem skew_complements :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (a b : Line F), IsLine3 a → IsLine3 b → Skew a b →
      ∀ f g : Row2 F →ₗ[F] Hom4 F, CoversLift a f → CoversLift b g →
        Function.Bijective (fun p : Block2 F => f p.1 + g p.2) :=
  Impl.Applications.Wolff.Regulus.SkewComplements.Main.skew_complements

end Targets.C08C1
