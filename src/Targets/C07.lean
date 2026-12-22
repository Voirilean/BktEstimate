import BktEstimate.Specs.MainStatement
import Targets.C01
import Targets.C06
import BktEstimate.Impl.Applications.DistanceSet

theorem verify_c07 : Specs.MainStatement.Theorem7_1_Prop :=
  Impl.Applications.DistanceSet.theorem7_1
