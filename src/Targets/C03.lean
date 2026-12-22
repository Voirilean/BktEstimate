import BktEstimate.Specs.MainStatement
import BktEstimate.Specs.CombinatoricsHelpers
import Targets.C01
import Targets.C02
import BktEstimate.Impl.SumProduct.PolynomialEstimate

namespace Targets.C03

/-- Katz-Tao lemma (Lemma 2.4): small `A + A` and `A · A` yields a large refinement `A'`
with small `A' · A' - A' · A'`. -/
theorem katz_tao_lemma_2_4 :
    ∃ (c C C' : ℝ), 0 < c ∧ 0 < C ∧ 0 < C' ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (A : Finset F) (K : ℝ),
        A.Nonempty → 1 ≤ K →
        ((Specs.MainStatement.sumset A A).card : ℝ) ≤ K * (A.card : ℝ) →
        ((Specs.MainStatement.prodset A A).card : ℝ) ≤ K * (A.card : ℝ) →
        ∃ A' ⊆ A, A'.Nonempty ∧
          (A'.card : ℝ) ≥ c * K ^ (-C) * (A.card : ℝ) ∧
          ((Specs.MainStatement.sumset
            (Specs.MainStatement.prodset A' A')
            ((Specs.MainStatement.prodset A' A').image (-·))).card : ℝ) ≤
            C' * K ^ C * (A'.card : ℝ) :=
  Impl.SumProduct.PolynomialEstimate.katz_tao_lemma_2_4

/-- Iterated polynomial sum-product estimate (Lemma 3.1). -/
theorem iterated_poly_estimate :
    ∀ (n : ℕ) (p : Specs.CombinatoricsHelpers.PolyExpr n),
      ∃ C_p : ℝ, 0 < C_p ∧
        ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (A : Finset F) (K : ℝ),
          1 ≤ K → (1 : F) ∈ A →
          ((Specs.MainStatement.sumset
            (Specs.MainStatement.prodset A A)
            ((Specs.MainStatement.prodset A A).image (-·))).card : ℝ) ≤
            K * (A.card : ℝ) →
          ((Specs.CombinatoricsHelpers.evalPolySet F A p).card : ℝ) ≤
            C_p * K ^ C_p * (A.card : ℝ) :=
  Impl.SumProduct.PolynomialEstimate.iterated_poly_estimate

end Targets.C03
