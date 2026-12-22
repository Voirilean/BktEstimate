import BktEstimate.Specs.MainStatement
import BktEstimate.Impl.Incidence.GridMultiplicativeDegree

namespace Targets.C06A4M1

theorem graph_degree_sums :
    ∀ {α : Type} [CommGroup α] [DecidableEq α]
      (U V : Finset α) (G : Finset (α × α)) (S : Finset α),
      G ⊆ U ×ˢ V →
      (G.image fun p => p.1 * p.2) ⊆ S →
      (G.card : ℝ) ≤ (U.card : ℝ) * (S.card : ℝ) ∧
      (G.card : ℝ) ≤ (V.card : ℝ) * (S.card : ℝ) :=
  Impl.Incidence.GridMultiplicativeDegree.graph_degree_sums

theorem prodset_card_le_sq :
    ∀ {α : Type} [CommGroup α] [DecidableEq α] (A : Finset α),
      ((Specs.MainStatement.prodset A A).card : ℝ) ≤ (A.card : ℝ) ^ 2 :=
  Impl.Incidence.GridMultiplicativeDegree.prodset_card_le_sq

end Targets.C06A4M1
