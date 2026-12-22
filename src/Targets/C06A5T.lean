import BktEstimate.Specs.MainStatement
import BktEstimate.Impl.Incidence.GridMultiplicativeProduct

namespace Targets.C06A5T

theorem extract_translated :
  ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧
    ∀ (q : ℕ) [Fact q.Prime] (A Aadd B : Finset (ZMod q))
      (x₀ : ZMod q) (H K : ℝ),
      Aadd ⊆ A → x₀ ∈ A → 0 < H → 1 ≤ K →
      (A.card : ℝ) ≤ K * H → (B.card : ℝ) ≤ K * H →
      H ^ 2 ≤ K * (((B ×ˢ Aadd).filter fun p =>
        p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ (1 - p.1) * x₀ + p.1 * p.2 ∈ A ∧ p.2 ≠ x₀).card : ℝ) →
      ∃ W ⊆ Aadd.image (fun x => x - x₀), W.Nonempty ∧ 0 ∉ W ∧
        c * K ^ (-C) * H ≤ (W.card : ℝ) ∧
        ((Specs.MainStatement.prodset W W).card : ℝ) ≤ C * K ^ C * H ∧
        ((Specs.MainStatement.sumset W W).card : ℝ) ≤ ((Specs.MainStatement.sumset Aadd Aadd).card : ℝ) :=
  Impl.Incidence.GridMultiplicativeProduct.extract_translated

end Targets.C06A5T
