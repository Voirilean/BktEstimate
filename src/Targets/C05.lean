import BktEstimate.Specs.MainStatement
import Targets.C01
import Targets.C03
import BktEstimate.Impl.SumProduct.Theorem4_3

theorem verify_c05 : Specs.MainStatement.Theorem4_3_Prop :=
  Impl.SumProduct.Theorem4_3.theorem4_3
