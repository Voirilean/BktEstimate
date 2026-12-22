import BktEstimate.Specs.MainStatement
import BktEstimate.Impl.Incidence.ResidualCubic.Assembly

theorem verify_l03 : Impl.Incidence.ResidualCubic.Assembly.Statement :=
  Impl.Incidence.ResidualCubic.Assembly.absorption_core
