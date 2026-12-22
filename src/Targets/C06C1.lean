import BktEstimate.Specs.MainStatement
import Targets.C01
import BktEstimate.Impl.Incidence.IncidenceRegularization

namespace Targets.C06C1

theorem verify_incidence_regularization :
    Impl.Incidence.IncidenceRegularization.RegularizationStatement :=
  Impl.Incidence.IncidenceRegularization.regularization

end Targets.C06C1
