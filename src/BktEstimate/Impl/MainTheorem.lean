import BktEstimate.Specs.MainStatement
import BktEstimate.Impl.SumProduct.Theorem1_1
import BktEstimate.Impl.SumProduct.Theorem4_3
import BktEstimate.Impl.Incidence.Theorem6_2
import BktEstimate.Impl.Applications.DistanceSet
import BktEstimate.Impl.Applications.WolffAxiom3D
import BktEstimate.Impl.Applications.Kakeya3D

namespace Impl.MainTheorem

/-- The six results in the project's locked statement of the BKT paper. -/
theorem main_paper_theorems : Specs.MainStatement.MainPaperProp := by
  exact ⟨Impl.SumProduct.Theorem1_1.theorem1_1,
    Impl.SumProduct.Theorem4_3.theorem4_3,
    Impl.Incidence.Theorem6_2.theorem6_2,
    Impl.Applications.DistanceSet.theorem7_1,
    Impl.Applications.WolffAxiom3D.theorem8_1,
    Impl.Applications.Kakeya3D.kakeya3d⟩

end Impl.MainTheorem
