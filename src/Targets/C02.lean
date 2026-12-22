import BktEstimate.Specs.MainStatement
import BktEstimate.Impl.Combinatorics.BalogSzemerediGowers

namespace Targets.C02

/-- Bipartite path-of-length-3 lemma (core of Gowers' Balog-Szemerédi proof). -/
theorem bipartite_path3_lemma :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧
      ∀ {α β : Type} [DecidableEq α] [DecidableEq β]
        (A : Finset α) (B : Finset β) (G : Finset (α × β)) (K : ℝ),
        G ⊆ A ×ˢ B → A.Nonempty → B.Nonempty → 1 ≤ K →
        (G.card : ℝ) ≥ (A.card : ℝ) * (B.card : ℝ) / K →
        ∃ A' ⊆ A, ∃ B' ⊆ B, A'.Nonempty ∧ B'.Nonempty ∧
          (A'.card : ℝ) ≥ c * K ^ (-C) * (A.card : ℝ) ∧
          (B'.card : ℝ) ≥ c * K ^ (-C) * (B.card : ℝ) ∧
          ∀ a' ∈ A', ∀ b' ∈ B',
            (((B ×ˢ A).filter fun p => (a', p.1) ∈ G ∧ (p.2, p.1) ∈ G ∧ (p.2, b') ∈ G).card : ℝ) ≥
              c * K ^ (-C) * (A.card : ℝ) * (B.card : ℝ) :=
  Impl.Combinatorics.BalogSzemerediGowers.bipartite_path3_lemma

/-- Additive Balog-Szemerédi-Gowers theorem (Theorem 2.3). -/
theorem balog_szemeredi_gowers_add :
    ∃ (c C C' : ℝ), 0 < c ∧ 0 < C ∧ 0 < C' ∧
      ∀ {α : Type} [AddCommGroup α] [DecidableEq α]
        (A B : Finset α) (G : Finset (α × α)) (K : ℝ),
        G ⊆ A ×ˢ B → A.Nonempty → B.Nonempty → 1 ≤ K →
        (G.card : ℝ) ≥ (A.card : ℝ) * (B.card : ℝ) / K →
        ∃ A' ⊆ A, ∃ B' ⊆ B, A'.Nonempty ∧ B'.Nonempty ∧
          (A'.card : ℝ) ≥ c * K ^ (-C) * (A.card : ℝ) ∧
          (B'.card : ℝ) ≥ c * K ^ (-C) * (B.card : ℝ) ∧
          ((Specs.MainStatement.sumset A' B').card : ℝ) ≤
            C' * K ^ C * ((G.image fun p => p.1 + p.2).card : ℝ) ^ 3 /
              ((A.card : ℝ) * (B.card : ℝ)) :=
  Impl.Combinatorics.BalogSzemerediGowers.balog_szemeredi_gowers_add

/-- Multiplicative Balog-Szemerédi-Gowers theorem (Theorem 2.3). -/
theorem balog_szemeredi_gowers_mul :
    ∃ (c C C' : ℝ), 0 < c ∧ 0 < C ∧ 0 < C' ∧
      ∀ {α : Type} [CommGroup α] [DecidableEq α]
        (A B : Finset α) (G : Finset (α × α)) (K : ℝ),
        G ⊆ A ×ˢ B → A.Nonempty → B.Nonempty → 1 ≤ K →
        (G.card : ℝ) ≥ (A.card : ℝ) * (B.card : ℝ) / K →
        ∃ A' ⊆ A, ∃ B' ⊆ B, A'.Nonempty ∧ B'.Nonempty ∧
          (A'.card : ℝ) ≥ c * K ^ (-C) * (A.card : ℝ) ∧
          (B'.card : ℝ) ≥ c * K ^ (-C) * (B.card : ℝ) ∧
          ((Specs.MainStatement.prodset A' B').card : ℝ) ≤
            C' * K ^ C * ((G.image fun p => p.1 * p.2).card : ℝ) ^ 3 /
              ((A.card : ℝ) * (B.card : ℝ)) :=
  Impl.Combinatorics.BalogSzemerediGowers.balog_szemeredi_gowers_mul

end Targets.C02
