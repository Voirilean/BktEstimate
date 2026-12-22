import BktEstimate.Specs.MainStatement
import Targets.C01
import Targets.C06B
import Targets.C06C1
import BktEstimate.Impl.Incidence.TwoBushExtraction

namespace Targets.C06C2

theorem verify_two_bush_extraction :
    Impl.Incidence.TwoBushExtraction.TwoBushStatement :=
  Impl.Incidence.TwoBushExtraction.two_bush_extraction

end Targets.C06C2
