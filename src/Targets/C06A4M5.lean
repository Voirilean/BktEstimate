import BktEstimate.Specs.MainStatement
import BktEstimate.Impl.Incidence.GridProductOuterScales

namespace Targets.C06A4M5

theorem small_prodset_outer_scales :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧
      ∀ {α : Type} [CommGroup α] [DecidableEq α]
        (U V : Finset α) (G : Finset (α × α)) (S : Finset α) (K : ℝ),
        G ⊆ U ×ˢ V → U.Nonempty → V.Nonempty → 1 ≤ K →
        (G.card : ℝ) * K ≥ (U.card : ℝ) * (V.card : ℝ) →
        (G.image fun p => p.1 * p.2) ⊆ S →
        ((S.card : ℝ) ^ 3 ≤ K ^ 4 * ((U.card : ℝ) ^ 2 * (V.card : ℝ)) ∨
          (U.card : ℝ) * (V.card : ℝ) ^ 3 ≤ K ^ 4 * (S.card : ℝ) ^ 3) →
        ∃ V' ⊆ V, V'.Nonempty ∧
          (V'.card : ℝ) ≥ c * K ^ (-C) * (V.card : ℝ) ∧
          ((Specs.MainStatement.prodset V' V').card : ℝ) ≤
            C * K ^ C * (S.card : ℝ) ^ 3 /
              ((U.card : ℝ) * (V.card : ℝ)) :=
  Impl.Incidence.GridProductOuterScales.small_prodset_outer_scales

end Targets.C06A4M5
