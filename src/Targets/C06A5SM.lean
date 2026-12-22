import BktEstimate.Specs.MainStatement
import Targets.C06A1
import Targets.C06A4B
import Targets.C06A5T
import BktEstimate.Impl.Incidence.GridTranslatedRefinement

namespace Targets.C06A5SM

theorem refine_with_small_sum_and_product :
    ∃ E M₀ : ℝ, 1 ≤ E ∧ 2 ≤ M₀ ∧
      ∀ (q : ℕ) [Fact q.Prime] (A B X : Finset (ZMod q)) (H M : ℝ),
        0 < H → M₀ ≤ M → M ^ 6 ≤ H →
        (A.card : ℝ) ≤ M * H → (B.card : ℝ) ≤ M * H →
        X ⊆ A → H ≤ M * (X.card : ℝ) →
        ((Specs.MainStatement.sumset X X).card : ℝ) ≤ M * H →
        (∀ x ∈ X, H ^ 2 ≤ M * ((Impl.Incidence.GridPopularSlice.fiber A B x).card : ℝ)) →
        ∃ W : Finset (ZMod q), H ≤ M ^ E * (W.card : ℝ) ∧
          (W.card : ℝ) ≤ M ^ E * H ∧
          max ((Specs.MainStatement.sumset W W).card : ℝ)
            ((Specs.MainStatement.prodset W W).card : ℝ) ≤ M ^ E * H :=
  Impl.Incidence.GridTranslatedRefinement.refine_with_small_sum_and_product

end Targets.C06A5SM
