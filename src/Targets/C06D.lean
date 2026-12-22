import BktEstimate.Specs.MainStatement
import Targets.C01
import Targets.C06B
import Targets.C06C
import BktEstimate.Impl.Incidence.CollinearTriples

namespace Targets.C06D

theorem collinear_triples_from_high_incidences :
    ∃ (C₀ K_exp c₁ C₁ ε_D : ℝ),
      0 < C₀ ∧ 0 < K_exp ∧ 0 < c₁ ∧ 0 < C₁ ∧ 0 < ε_D ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ ε_D →
        ∃ (N₀ : ℝ), 1 < N₀ ∧
          ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F]
            (N : ℝ) (P : Finset (Specs.MainStatement.ProjPoint F))
            (L : Finset (Specs.MainStatement.ProjLine F)),
            N₀ ≤ N →
            (P.card : ℝ) ≤ N →
            (L.card : ℝ) ≤ N →
            C₀ * N ^ ((3 : ℝ) / 2 - ε) ≤ (Specs.MainStatement.projIncidences P L : ℝ) →
            ∃ (A B : Finset F),
              (A.card : ℝ) ≤ C₁ * N ^ ((1 : ℝ) / 2 + K_exp * ε) ∧
              (B.card : ℝ) ≤ C₁ * N ^ ((1 : ℝ) / 2 + K_exp * ε) ∧
              c₁ * N ^ ((3 : ℝ) / 2 - K_exp * ε) ≤
                (((B ×ˢ A ×ˢ A).filter (fun p =>
                  p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ (1 - p.1) * p.2.1 + p.1 * p.2.2 ∈ A)).card : ℝ) :=
  Impl.Incidence.CollinearTriples.collinear_triples_from_high_incidences

end Targets.C06D
