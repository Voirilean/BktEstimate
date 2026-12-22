import BktEstimate.Specs.MainStatement
import Targets.C06A1
import Targets.C06A2
import Targets.C06A3
import BktEstimate.Impl.Incidence.GridAdditiveRefinement

namespace Targets.C06A5SA

theorem refine_with_popular_fibers :
    ∃ D L₀ : ℝ, 1 ≤ D ∧ 2 ≤ L₀ ∧
      ∀ (q : ℕ) [Fact q.Prime] (A B : Finset (ZMod q)) (H L : ℝ),
        0 < H → L₀ ≤ L →
        (A.card : ℝ) ≤ L * H → (B.card : ℝ) ≤ L * H →
        H ^ 3 ≤ L * ((Impl.Incidence.GridPopularSlice.collinearTriples A B).card : ℝ) →
        ∃ X ⊆ A, H ≤ L ^ D * (X.card : ℝ) ∧
          ((Specs.MainStatement.sumset X X).card : ℝ) ≤ L ^ D * H ∧
          ∀ x ∈ X, H ^ 2 ≤ L ^ D * ((Impl.Incidence.GridPopularSlice.fiber A B x).card : ℝ) :=
  Impl.Incidence.GridAdditiveRefinement.refine_with_popular_fibers

end Targets.C06A5SA
