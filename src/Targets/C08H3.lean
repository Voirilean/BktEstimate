import BktEstimate.Specs.WolffEncoding
import BktEstimate.Impl.Applications.Wolff.ProjectiveEncoding.ProjectiveAlgebra

namespace Targets.C08H3

open Specs.MainStatement Specs.WolffGeometry Specs.WolffEncoding
open Classical

theorem pointCode_injective :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (p q : Stem F),
      pointCode p = pointCode q → p = q :=
  Impl.Applications.Wolff.ProjectiveEncoding.ProjectiveAlgebra.pointCode_injective

theorem proportional :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (d' d : Bristle F),
      lineCode d' = lineCode d →
      ∃ c : F, c ≠ 0 ∧ d'.u * d'.z = c * (d.u * d.z) ∧
        d'.v * (d'.z - 1) = c * (d.v * (d.z - 1)) ∧ d'.w = c * d.w :=
  Impl.Applications.Wolff.ProjectiveEncoding.ProjectiveAlgebra.proportional

theorem hit_incident :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (e : Frame F) (p : Stem F) (d : Bristle F),
      Meets (bristleLine e d) (stemLine e p) → projIncident (pointCode p) (lineCode d) :=
  Impl.Applications.Wolff.ProjectiveEncoding.ProjectiveAlgebra.hit_incident

end Targets.C08H3
