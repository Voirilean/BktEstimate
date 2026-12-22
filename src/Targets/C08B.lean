import BktEstimate.Specs.WolffGeometry
import BktEstimate.Impl.Applications.Wolff.PopularCore.Main

namespace Targets.C08B

open Specs.MainStatement Specs.WolffGeometry
open Classical

theorem popular_core :
    ∀ {α : Type} [DecidableEq α] (n D : ℝ) (L : Finset (Finset α)) (P : Finset α),
      0 < n → 64 ≤ D →
      n ^ 4 / D ≤ (L.card : ℝ) → (L.card : ℝ) ≤ D * n ^ 4 →
      (P.card : ℝ) ≤ D * n ^ 5 →
      (∀ l ∈ L, (l.card : ℝ) = n ^ 2 ∧ l ⊆ P) →
      ∃ M ⊆ L, M.Nonempty ∧ Rich M n D :=
  Impl.Applications.Wolff.PopularCore.Main.popular_core

end Targets.C08B
