import BktEstimate.Specs.MainStatement
import BktEstimate.Impl.Incidence.ConcentratedGridProductLabels

namespace Targets.C06A4M6D

open Specs.MainStatement (prodset)

theorem cubic_bound_of_concentrated_product_labels :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧
      ∀ {α : Type} [CommGroup α] [DecidableEq α]
        (U V : Finset α) (G : Finset (α × α)) (T : Finset α) (K : ℝ),
        let S := G.image fun p => p.1 * p.2
        G ⊆ U ×ˢ V → U.Nonempty → V.Nonempty → 1 ≤ K → T ⊆ S →
        (U.card : ℝ) * (V.card : ℝ) ≤
          (2 * K) * ((G.filter fun p => p.1 * p.2 ∈ T).card : ℝ) →
        (T.card : ℝ) ^ 6 ≤ (S.card : ℝ) ^ 3 * (U.card : ℝ) ^ 2 * (V.card : ℝ) →
        ∃ W ⊆ V, W.Nonempty ∧
          (W.card : ℝ) ≥ c * K ^ (-C) * (V.card : ℝ) ∧
          ((prodset W W).card : ℝ) ≤ C * K ^ C * (S.card : ℝ) ^ 3 /
            ((U.card : ℝ) * (V.card : ℝ)) :=
  Impl.Incidence.ConcentratedGridProductLabels.cubic_bound_of_concentrated_product_labels

end Targets.C06A4M6D
