import BktEstimate.Specs.MainStatement
import BktEstimate.Impl.Incidence.GridPopularSlice

namespace Targets.C06A1

theorem triples_card_eq_sum_fiber :
    ∀ {q : ℕ} (A B : Finset (ZMod q)),
      (Impl.Incidence.GridPopularSlice.collinearTriples A B).card =
        ∑ x1 ∈ A, (Impl.Incidence.GridPopularSlice.fiber A B x1).card :=
  Impl.Incidence.GridPopularSlice.triples_card_eq_sum_fiber

theorem popular_fiber_subset :
    ∀ {q : ℕ} (A B : Finset (ZMod q)),
      ∃ A' ⊆ A,
        (∀ x1 ∈ A',
          ((Impl.Incidence.GridPopularSlice.collinearTriples A B).card : ℝ) ≤
            ((Impl.Incidence.GridPopularSlice.fiber A B x1).card : ℝ) * 2 * (A.card : ℝ)) ∧
        ((Impl.Incidence.GridPopularSlice.collinearTriples A B).card : ℝ) ≤
          (((Impl.Incidence.GridPopularSlice.collinearTriples A B).filter
            fun p => p.2.2 ∈ A').card : ℝ) * 2 ∧
        ((Impl.Incidence.GridPopularSlice.collinearTriples A B).card : ℝ) ≤
          (A'.card : ℝ) * (A.card : ℝ) * (B.card : ℝ) * 2 :=
  Impl.Incidence.GridPopularSlice.popular_fiber_subset

end Targets.C06A1
