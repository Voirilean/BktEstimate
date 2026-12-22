import BktEstimate.Specs.MainStatement
import Targets.C01
import BktEstimate.Impl.Incidence.PopularityTwoBushes

namespace Targets.C06C

open Classical

theorem two_bushes_from_high_incidences :
    ∃ (C₀ K₁ c₁ c_L c_P : ℝ),
      0 < C₀ ∧ 0 < K₁ ∧ 0 < c₁ ∧ 0 < c_L ∧ 0 < c_P ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ (1 : ℝ) / 24 →
        ∃ (N₀ : ℝ), 1 < N₀ ∧
          ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F]
            (N : ℝ) (P : Finset (Specs.MainStatement.ProjPoint F))
            (L : Finset (Specs.MainStatement.ProjLine F)),
            N₀ ≤ N →
            (P.card : ℝ) ≤ N →
            (L.card : ℝ) ≤ N →
            C₀ * N ^ ((3 : ℝ) / 2 - ε) ≤ (Specs.MainStatement.projIncidences P L : ℝ) →
            ∃ (P' : Finset (Specs.MainStatement.ProjPoint F))
              (L' : Finset (Specs.MainStatement.ProjLine F))
              (p₀ p₁ : Specs.MainStatement.ProjPoint F) (m_L M_L : ℕ),
              P' ⊆ P ∧ L' ⊆ L ∧ p₀ ∈ P' ∧ p₁ ∈ P' ∧ p₀ ≠ p₁ ∧
              2 ≤ m_L ∧
              c_L * N ^ ((1 : ℝ) / 2 - ε) ≤ (m_L : ℝ) ∧
              (M_L : ℝ) ≤ N ^ ((1 : ℝ) / 2 + ε) ∧
              (∀ l ∈ L', m_L ≤ (P'.filter fun p => Specs.MainStatement.projIncident p l).card) ∧
              (∀ l ∈ L', (P'.filter fun p => Specs.MainStatement.projIncident p l).card ≤ M_L) ∧
              (∀ p ∈ P', c_P * N ^ ((1 : ℝ) / 2 - ε) ≤
                ((L.filter fun l => Specs.MainStatement.projIncident p l).card : ℝ)) ∧
              c₁ * N ^ ((1 : ℝ) - K₁ * ε) ≤
                ((P'.filter fun p =>
                  (p ≠ p₀ ∧ ∃ l ∈ L', Specs.MainStatement.projIncident p l ∧
                    Specs.MainStatement.projIncident p₀ l) ∧
                  (p ≠ p₁ ∧ ∃ l ∈ L', Specs.MainStatement.projIncident p l ∧
                    Specs.MainStatement.projIncident p₁ l)).card : ℝ) :=
  Impl.Incidence.PopularityTwoBushes.two_bushes_from_high_incidences

end Targets.C06C
