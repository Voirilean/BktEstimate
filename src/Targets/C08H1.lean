import BktEstimate.Specs.WolffEncoding
import Targets.C08A
import BktEstimate.Impl.Applications.Wolff.ProjectiveEncoding.Normalization

namespace Targets.C08H1

open Specs.MainStatement Specs.WolffGeometry Specs.WolffEncoding
open Classical

theorem normalize_frame :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (a b s : Line F),
      IsLine3 a → IsLine3 b → IsLine3 s → Skew a b → Joins a b s →
      ∃ e : Frame F, a = baseA e ∧ b = baseB e ∧ s = pivot e :=
  Impl.Applications.Wolff.ProjectiveEncoding.Normalization.normalize_frame

end Targets.C08H1
