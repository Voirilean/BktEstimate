import BktEstimate.Specs.MainStatement
import BktEstimate.Impl.Incidence.TwoBushesAssembly

/-!
# Popularity regularization and two-bushes extraction in PF³

This module packages the assembled two-bushes statement of card `C06C`.  The
earlier cards `C06C1`, `C06C2`, `C06C3` established, respectively, incidence
regularization, the single-bush extractor, and the assembled two-bushes theorem
`Impl.Incidence.TwoBushesAssembly.main`.  The proposition fixed by
`two_bushes_from_high_incidences` on card C06C is definitionally the same as
`Impl.Incidence.TwoBushesAssembly.MainStatement`, so the theorem below is
obtained by re-exporting that proof.

The mathematical content is the Bourgain--Katz--Tao popularity argument: from
`C₀ N^{3/2-ε}` incidences in PF³ one first regularizes to a configuration with
bounded point and line degrees, then extracts two points `p₀, p₁` with
`Ω(N^{1-6ε})` common neighbours having both a popular line bundle and a
popularity lower bound, yielding two bushes.
-/

namespace Impl.Incidence.PopularityTwoBushes

open Classical

/-- The two-bushes theorem: high incidence count forces a pair of popular
points sharing a large set of common neighbours (two bushes). -/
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
                    Specs.MainStatement.projIncident p₁ l)).card : ℝ) := by
  exact Impl.Incidence.TwoBushesAssembly.main

end Impl.Incidence.PopularityTwoBushes
