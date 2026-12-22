import BktEstimate.Specs.WolffGeometry
import Targets.C08A
import BktEstimate.Impl.Applications.Wolff.ProjectiveEncoding.Main

namespace Targets.C08H

open Specs.MainStatement Specs.WolffGeometry
open Classical

theorem projective_encoding :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (a b s : Line F) (S H : Family F) (B : ℝ),
      IsLine3 a → IsLine3 b → IsLine3 s → Skew a b → Joins a b s →
      Chart a b s S H → 0 ≤ B → TripleBound H B → Encoded S H B :=
  Impl.Applications.Wolff.ProjectiveEncoding.Main.projective_encoding

end Targets.C08H
