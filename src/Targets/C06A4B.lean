import BktEstimate.Specs.MainStatement
import BktEstimate.Impl.Incidence.GridPopularSlice
import BktEstimate.Impl.Incidence.PopularAbscissa

namespace Targets.C06A4B

theorem popular_abscissa :
    ∀ {q : ℕ} (A A_add B : Finset (ZMod q)) (θ : ℝ),
      A.Nonempty → 0 < θ →
      (∀ x1 ∈ A_add, θ ≤ ((Impl.Incidence.GridPopularSlice.fiber A B x1).card : ℝ)) →
      4 * (B.card : ℝ) * (A.card : ℝ) ≤ (A_add.card : ℝ) * θ →
      ∃ x0 ∈ A,
        (3 / 4 : ℝ) * (A_add.card : ℝ) * θ / (A.card : ℝ) ≤
          (((B ×ˢ A_add).filter fun p =>
            p.1 ≠ 0 ∧ p.1 ≠ 1 ∧
            (1 - p.1) * x0 + p.1 * p.2 ∈ A ∧ p.2 ≠ x0).card : ℝ) :=
  Impl.Incidence.PopularAbscissa.popular_abscissa

end Targets.C06A4B
