import BktEstimate.Specs.MainStatement
import BktEstimate.Impl.Incidence.GridPopularSlice
import BktEstimate.Impl.Incidence.GridPopularSlope

namespace Targets.C06A2

theorem exists_popular_slope :
    ∀ {q : ℕ} (A A' B : Finset (ZMod q)),
      0 < (((Impl.Incidence.GridPopularSlice.collinearTriples A B).filter
        fun p => p.2.2 ∈ A').card : ℝ) →
      ∃ t0 ∈ B, t0 ≠ 0 ∧ t0 ≠ 1 ∧
        (((Impl.Incidence.GridPopularSlice.collinearTriples A B).filter
          fun p => p.2.2 ∈ A').card : ℝ) ≤
          (((A ×ˢ A').filter fun p => (1 - t0) * p.1 + t0 * p.2 ∈ A).card : ℝ) *
            (B.card : ℝ) :=
  Impl.Incidence.GridPopularSlope.exists_popular_slope

end Targets.C06A2
