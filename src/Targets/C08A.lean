import BktEstimate.Specs.WolffGeometry
import BktEstimate.Impl.Applications.Wolff.AffineGeometry.Main

namespace Targets.C08A

open Specs.MainStatement Specs.WolffGeometry
open Classical

theorem line_card :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (l : Line F),
      IsLine3 l → l.card = Fintype.card F :=
  Impl.Applications.Wolff.AffineGeometry.Main.line_card

theorem line_eq :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (l k : Line F) (x y : Point F),
      IsLine3 l → IsLine3 k → x ≠ y → x ∈ l → y ∈ l → x ∈ k → y ∈ k → l = k :=
  Impl.Applications.Wolff.AffineGeometry.Main.line_eq

theorem line_in_plane :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (l π : Line F) (x y : Point F),
      IsLine3 l → IsPlane3 π → x ≠ y → x ∈ l → y ∈ l → x ∈ π → y ∈ π → l ⊆ π :=
  Impl.Applications.Wolff.AffineGeometry.Main.line_in_plane

theorem spanning_plane :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (l k : Line F),
      IsLine3 l → IsLine3 k → l ≠ k → Meets l k →
      ∃ π : Line F, IsPlane3 π ∧ l ⊆ π ∧ k ⊆ π :=
  Impl.Applications.Wolff.AffineGeometry.Main.spanning_plane

end Targets.C08A
