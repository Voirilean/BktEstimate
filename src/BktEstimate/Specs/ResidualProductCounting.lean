import Mathlib.Tactic
import BktEstimate.Specs.MainStatement

namespace Specs.ResidualProductCounting

open Specs.MainStatement (prodset)

/-- Number of triples (a,b,s) in U × V × S with b*s/a = z. -/
def tripleMultiplicity {α : Type} [CommGroup α] [DecidableEq α]
    (U V S : Finset α) (z : α) : ℕ :=
  ((U ×ˢ (V ×ˢ S)).filter fun t => t.2.1 * t.2.2 / t.1 = z).card

/-- Products below both the ordered-pair and unrestricted triple thresholds. -/
noncomputable def sparseRareProducts {α : Type} [CommGroup α] [DecidableEq α]
    (U V S : Finset α) (L : ℝ) : Finset α := by
  classical
  exact (prodset V V).filter fun z =>
    (((V ×ˢ V).filter fun p => p.1 * p.2 = z).card : ℝ) * (S.card : ℝ) ^ 3 <
      (U.card : ℝ) * (V.card : ℝ) ^ 3 ∧
    L * (S.card : ℝ) ^ 2 * (tripleMultiplicity U V S z : ℝ) <
      ((U.card : ℝ) * (V.card : ℝ)) ^ 2

/-- Sum over labels of the four-row union bound, capped separately at one per label. -/
noncomputable def cappedFourthMoment {ι β γ : Type}
    [DecidableEq ι] [DecidableEq β] [DecidableEq γ]
    (U : Finset ι) (Y : Finset β) (N : β → Finset ι)
    (f : β × β → γ) (D : Finset γ) : ℝ := by
  classical
  exact ∑ z ∈ D, min (1 : ℝ)
    (∑ p ∈ (Y ×ˢ Y).filter (fun p => f p = z),
      ((((N p.1 ∩ N p.2).card : ℝ) / (U.card : ℝ)) ^ 4))

end Specs.ResidualProductCounting
