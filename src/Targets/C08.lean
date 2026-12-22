import BktEstimate.Specs.MainStatement
import Targets.C01
import Targets.C06
import BktEstimate.Impl.Applications.WolffAxiom3D

theorem verify_c08 : Specs.MainStatement.Theorem8_1_Prop :=
  Impl.Applications.WolffAxiom3D.theorem8_1
