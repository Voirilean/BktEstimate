import BktEstimate.Specs.ResidualProductCounting

namespace Specs.ExceptionalProductColumns

open Specs.ResidualProductCounting (tripleMultiplicity)

/-- Labels reached from column y via a common row and a column x for which
    the ambient triple fiber of x*y is below the threshold. -/
noncomputable def sparseColumnLabels {α : Type} [CommGroup α] [DecidableEq α]
    (U V S : Finset α) (G : Finset (α × α)) (L : ℝ) (y : α) : Finset α := by
  classical
  let X := V.filter fun x =>
    L * (S.card : ℝ) ^ 2 * (tripleMultiplicity U V S (x * y) : ℝ) <
      ((U.card : ℝ) * (V.card : ℝ)) ^ 2
  exact X.biUnion fun x =>
    ((U.filter fun a => (a, x) ∈ G ∧ (a, y) ∈ G).image fun a => a * x)

/-- Sum of the per-column counts, with each visible label counted once per column. -/
noncomputable def sparseColumnLabelTotal {α : Type} [CommGroup α] [DecidableEq α]
    (U V S : Finset α) (G : Finset (α × α)) (L : ℝ) : ℝ :=
  ∑ y ∈ V, ((sparseColumnLabels U V S G L y).card : ℝ)

end Specs.ExceptionalProductColumns
