import BktEstimate.Specs.WolffGeometry
import Targets.C08A
import Targets.C08C
import BktEstimate.Impl.Applications.Wolff.Nonconcentration.Main

namespace Targets.C08D

open Specs.MainStatement Specs.WolffGeometry
open Classical

theorem nonconcentration :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (n D : ℝ) (M : Family F),
      Scale F n D → Core M n D →
      PlaneBound M (n * D ^ 13) ∧ TripleBound M (n * D ^ 13) :=
  Impl.Applications.Wolff.Nonconcentration.Main.nonconcentration

end Targets.C08D
