import BktEstimate.Specs.MainStatement
import Targets.C01
import Targets.C02
import BktEstimate.Impl.Incidence.GridAdditiveSumset

namespace Targets.C06A3

theorem small_sumset_from_slope :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧
      ∀ {q : ℕ} [Fact q.Prime] (A A' : Finset (ZMod q)) (t0 : ZMod q) (K : ℝ),
        A' ⊆ A → t0 ≠ 0 → t0 ≠ 1 → A.Nonempty → A'.Nonempty → 1 ≤ K →
        (((A ×ˢ A').filter fun p => (1 - t0) * p.1 + t0 * p.2 ∈ A).card : ℝ) * K ≥
          (A.card : ℝ) * (A'.card : ℝ) →
        ∃ A_add ⊆ A', A_add.Nonempty ∧
          (A_add.card : ℝ) ≥ c * K ^ (-C) * (A'.card : ℝ) ∧
          ((Specs.MainStatement.sumset A_add A_add).card : ℝ) ≤
            C * K ^ C * (A.card : ℝ) ^ 3 / (A'.card : ℝ) ^ 2 :=
  Impl.Incidence.GridAdditiveSumset.small_sumset_from_slope

end Targets.C06A3
