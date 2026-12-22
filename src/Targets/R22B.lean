import BktEstimate.Specs.ResidualProductCounting
import BktEstimate.Impl.Incidence.ResidualProducts.FourRowLabelSampling

namespace Targets.R22B

open Specs.MainStatement (prodset)
open Specs.ResidualProductCounting

theorem sample_four_rows :
    ∀ {ι β γ : Type} [DecidableEq ι] [DecidableEq β] [DecidableEq γ]
      (U : Finset ι) (Y : Finset β) (N : β → Finset ι) (K : ℝ)
      (f : β × β → γ) (D : Finset γ),
      U.Nonempty → Y.Nonempty → 1 ≤ K →
      (∀ x ∈ Y, N x ⊆ U) →
      (∀ x ∈ Y, (U.card : ℝ) ≤ (2 * K) * ((N x).card : ℝ)) →
      ∃ W ⊆ Y, W.Nonempty ∧ (Y.card : ℝ) ≤ (32 * K ^ 4) * (W.card : ℝ) ∧
        ((((W ×ˢ W).image f) ∩ D).card : ℝ) ≤
          (32 * K ^ 4) * cappedFourthMoment U Y N f D :=
  Impl.Incidence.ResidualProducts.FourRowLabelSampling.sample_four_rows

end Targets.R22B
