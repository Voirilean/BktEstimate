import BktEstimate.Specs.MainStatement
import BktEstimate.Impl.Incidence.HorizontalProductWitnesses

namespace Targets.C06A4M6A

open Specs.MainStatement (prodset)

theorem popular_columns_product_bound :
    ∀ {α : Type} [CommGroup α] [DecidableEq α]
      (A V S : Finset α) (K : ℝ),
      A.Nonempty → V.Nonempty → 1 ≤ K →
      (∀ a ∈ A, (V.card : ℝ) ≤
        ((V.filter fun w => a * w ∈ S).card : ℝ) * (2 * K)) →
      ∃ W ⊆ V, W.Nonempty ∧
        (V.card : ℝ) ≤ (4 * K) * (W.card : ℝ) ∧
        ((prodset W W).card : ℝ) * (A.card : ℝ) ^ 2 ≤
          16 * K ^ 2 * (S.card : ℝ) ^ 2 * ((prodset A A).card : ℝ) :=
  Impl.Incidence.HorizontalProductWitnesses.popular_columns_product_bound

end Targets.C06A4M6A
