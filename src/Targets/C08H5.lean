import BktEstimate.Specs.WolffEncoding
import Targets.C08H3
import BktEstimate.Impl.Applications.Wolff.ProjectiveEncoding.HorizontalFiber

namespace Targets.C08H5

open Specs.MainStatement Specs.WolffGeometry Specs.WolffEncoding
open Classical

theorem horizontal_fiber :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (e : Frame F) (d : Bristle F),
      d.w = 0 → FiberPair e d :=
  Impl.Applications.Wolff.ProjectiveEncoding.HorizontalFiber.horizontal_fiber

end Targets.C08H5
