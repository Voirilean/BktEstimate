import BktEstimate.Specs.MainStatement
import Targets.C01
import Targets.C03
import BktEstimate.Impl.SumProduct.Theorem1_1

theorem verify_c04 : Specs.MainStatement.Theorem1_1_Prop :=
  Impl.SumProduct.Theorem1_1.theorem1_1
