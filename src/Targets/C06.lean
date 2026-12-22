import BktEstimate.Specs.MainStatement
import Targets.C01
import Targets.C02
import Targets.C04
import BktEstimate.Impl.Incidence.Theorem6_2

theorem verify_c06 : Specs.MainStatement.Theorem6_2_Prop :=
  Impl.Incidence.Theorem6_2.theorem6_2
