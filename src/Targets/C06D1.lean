import BktEstimate.Specs.MainStatement
import Targets.C01
import Targets.C06B
import Targets.C06C
import BktEstimate.Impl.CollinearTriples.GridIncidence

namespace Targets.C06D1

theorem verify_grid_incidence : Impl.CollinearTriples.GridIncidence.Statement :=
  Impl.CollinearTriples.GridIncidence.grid_incidence

end Targets.C06D1
