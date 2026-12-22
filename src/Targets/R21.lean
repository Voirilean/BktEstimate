import Mathlib.Tactic
import BktEstimate.Impl.Incidence.ResidualProducts.TwoRowSampling

namespace Targets.R21


theorem thin_low_codegrees
    {ι β : Type} [DecidableEq ι] [DecidableEq β]
    (U : Finset ι) (X : Finset β) (N : β → Finset ι) (K B : ℝ)
    (hU : U.Nonempty) (hX : X.Nonempty) (hK : 1 ≤ K) (hB : 0 ≤ B)
    (hN : ∀ x ∈ X, N x ⊆ U)
    (hdeg : ∀ x ∈ X, (U.card : ℝ) ≤ (2 * K) * ((N x).card : ℝ)) :
    ∃ W ⊆ X, W.Nonempty ∧
      (X.card : ℝ) ≤ (8 * K ^ 2) * (W.card : ℝ) ∧
      (((W ×ˢ W).filter fun p =>
        (((N p.1 ∩ N p.2).card : ℝ) ^ 2 * (X.card : ℝ) ^ 2 ≤
          (U.card : ℝ) ^ 2 * B)).card : ℝ) ≤ (8 * K ^ 2) * B :=
  Impl.Incidence.ResidualProducts.TwoRowSampling.thin_low_codegrees U X N K B hU hX hK hB hN hdeg

end Targets.R21
