import BktEstimate.Specs.MainStatement
import Targets.C06A4M6C
import BktEstimate.Impl.Incidence.ExceptionalConcentrated

namespace Targets.C06A4M6ED

open Specs.MainStatement (prodset)
open Targets.C06A4M6C (goodGridProducts)

theorem concentrated_case :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧
      ∀ {α : Type} [CommGroup α] [DecidableEq α]
        (U V : Finset α) (G : Finset (α × α)) (K : ℝ),
        let S := G.image fun p => p.1 * p.2
        let missing := (U ×ˢ V).filter fun p => p.1 * p.2 ∉ S
        G ⊆ U ×ˢ V → U.Nonempty → V.Nonempty → 1 ≤ K →
        (G.card : ℝ) * K ≥ (U.card : ℝ) * (V.card : ℝ) →
        (∀ u ∈ U, (V.card : ℝ) ≤
          ((G.filter fun p => p.1 = u).card : ℝ) * (2 * K)) →
        (∀ v ∈ V, (U.card : ℝ) ≤
          ((G.filter fun p => p.2 = v).card : ℝ) * (2 * K)) →
        K ^ 4 * ((U.card : ℝ) ^ 2 * (V.card : ℝ)) < (S.card : ℝ) ^ 3 →
        K ^ 4 * (S.card : ℝ) ^ 3 < (U.card : ℝ) * (V.card : ℝ) ^ 3 →
        (∀ T ⊆ S, (T.card : ℝ) ^ 6 ≤
          (S.card : ℝ) ^ 3 * (U.card : ℝ) ^ 2 * (V.card : ℝ) →
          (2 * K) * ((G.filter fun p => p.1 * p.2 ∈ T).card : ℝ) <
            (U.card : ℝ) * (V.card : ℝ)) →
        (∀ A ⊆ U, A.Nonempty → (S.card : ℝ) * (A.card : ℝ) ^ 2 <
          ((prodset A A).card : ℝ) * ((U.card : ℝ) * (V.card : ℝ))) →
        (S.card : ℝ) ^ 2 < (missing.card : ℝ) * (V.card : ℝ) →
        ¬ (∀ T ⊆ S, (T.card : ℝ) ^ 6 ≤
          (S.card : ℝ) ^ 3 * (U.card : ℝ) ^ 2 * (V.card : ℝ) →
          (2 * K) * ((G.filter fun p => p.1 * p.2 ∈ T).card : ℝ) <
            (U.card : ℝ) * (V.card : ℝ)) →
        ∃ W ⊆ V, W.Nonempty ∧
          (W.card : ℝ) ≥ c * K ^ (-C) * (V.card : ℝ) ∧
          (((prodset W W) \ goodGridProducts U V S V (C * K ^ C)).card : ℝ) *
            ((U.card : ℝ) * (V.card : ℝ)) ≤ C * K ^ C * (S.card : ℝ) ^ 3 :=
  Impl.Incidence.ExceptionalConcentrated.concentrated_case

end Targets.C06A4M6ED
