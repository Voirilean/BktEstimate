import BktEstimate.Specs.MainStatement
import Targets.C01
import Targets.C06C1
import Targets.C06C2
import BktEstimate.Impl.Incidence.TwoBushesAssembly

namespace Targets.C06C3

theorem verify_two_bushes_main :
    Impl.Incidence.TwoBushesAssembly.MainStatement :=
  Impl.Incidence.TwoBushesAssembly.main

end Targets.C06C3
