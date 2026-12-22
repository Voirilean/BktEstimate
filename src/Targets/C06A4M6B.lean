import BktEstimate.Specs.MainStatement
import BktEstimate.Impl.Incidence.SamplingRowsForProductGrowth

namespace Targets.C06A4M6B

open Specs.MainStatement (prodset)

theorem sample_rows_by_exception_count :
    ∀ {α : Type} [CommGroup α] [DecidableEq α]
      (U V S : Finset α) (t : ℕ), 1 ≤ t → t ≤ U.card →
      let E := (U ×ˢ V).filter fun p => p.1 * p.2 ∉ S
      ∃ A ⊆ U, A.card = t ∧
        U.card * (prodset A V).card ≤ U.card * S.card + t * E.card :=
  Impl.Incidence.SamplingRowsForProductGrowth.sample_rows_by_exception_count

theorem product_bound_of_few_exceptions :
    ∀ {α : Type} [CommGroup α] [DecidableEq α]
      (U V S : Finset α) (K : ℝ),
      let E := (U ×ˢ V).filter fun p => p.1 * p.2 ∉ S
      U.Nonempty → V.Nonempty → 1 ≤ K →
      (V.card : ℝ) ≤ 2 * K * (S.card : ℝ) →
      (S.card : ℝ) ≤ (U.card : ℝ) * (V.card : ℝ) →
      (E.card : ℝ) * (V.card : ℝ) ≤ (S.card : ℝ) ^ 2 →
      ((prodset V V).card : ℝ) * ((U.card : ℝ) * (V.card : ℝ)) ≤
        18 * K * (S.card : ℝ) ^ 3 :=
  Impl.Incidence.SamplingRowsForProductGrowth.product_bound_of_few_exceptions

end Targets.C06A4M6B
