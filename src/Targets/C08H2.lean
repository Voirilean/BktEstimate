import BktEstimate.Specs.WolffEncoding
import Targets.C08A
import BktEstimate.Impl.Applications.Wolff.ProjectiveEncoding.Parameters

namespace Targets.C08H2

open Specs.MainStatement Specs.WolffGeometry Specs.WolffEncoding
open Classical

theorem chart_parameters :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (e : Frame F) (S H : Family F),
      Chart (baseA e) (baseB e) (pivot e) S H →
      (∀ t ∈ S, ∃ p : Stem F, t = stemLine e p) ∧
      (∀ h ∈ H, ∃ d : Bristle F, h = bristleLine e d) :=
  Impl.Applications.Wolff.ProjectiveEncoding.Parameters.chart_parameters

end Targets.C08H2
