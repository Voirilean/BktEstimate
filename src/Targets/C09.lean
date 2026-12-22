import BktEstimate.Specs.MainStatement
import Targets.C08
import BktEstimate.Impl.Applications.Kakeya3D

theorem verify_c09 : Specs.MainStatement.Kakeya3D_Prop :=
  Impl.Applications.Kakeya3D.kakeya3d
