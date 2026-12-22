import BktEstimate.Specs.WolffGeometry
import Targets.C08A
import BktEstimate.Impl.Applications.Wolff.Hairbrush.Main

namespace Targets.C08F

open Specs.MainStatement Specs.WolffGeometry
open Classical

theorem brush_sizes :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (n D : ℝ) (M : Family F),
      Scale F n D → Core M n D →
      ∀ P : Finset (Point F), (P.card : ℝ) ≤ D * n ^ 5 → (∀ l ∈ M, l ⊆ P) →
        ∀ a ∈ M, ∀ b ∈ M, Skew a b → ∀ s ∈ M, Joins a b s →
          n ^ 3 / D ^ 7 ≤ ((brush M a b s).card : ℝ) ∧
          ((brush M a b s).card : ℝ) ≤ n ^ 3 * D ^ 3 :=
  Impl.Applications.Wolff.Hairbrush.Main.brush_sizes

theorem shared_endpoint_bound :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (M T : Family F) (B : ℝ),
      Lines M → PlaneBound M B → T ⊆ M →
      ∀ a ∈ M, ∀ b ∈ M, Skew a b → (∀ t ∈ T, Joins a b t) →
        ∀ s ∈ T, ((badPairs M T a b s).card : ℝ) ≤ 2 * B ^ 2 :=
  Impl.Applications.Wolff.Hairbrush.Main.shared_endpoint_bound

end Targets.C08F
