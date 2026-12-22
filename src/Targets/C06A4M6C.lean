import BktEstimate.Specs.MainStatement
import BktEstimate.Impl.Incidence.TypedGridProductPaths

namespace Targets.C06A4M6C

def gridProductPaths {α : Type} [CommGroup α] [DecidableEq α]
    (U V S : Finset α) (w w' : α) : Finset (α × α) :=
  (S ×ˢ U).filter fun p =>
    p.1 / w ∈ U ∧ p.1 / p.2 ∈ V ∧ p.2 * w' ∈ S

noncomputable def goodGridProducts {α : Type} [CommGroup α] [DecidableEq α]
    (U V S W : Finset α) (L : ℝ) : Finset α := by
  classical
  exact ((W ×ˢ W).filter fun p =>
    ((U.card : ℝ) * (V.card : ℝ)) ^ 2 ≤
      L * (S.card : ℝ) ^ 2 * ((gridProductPaths U V S p.1 p.2).card : ℝ)).image
    fun p => p.1 * p.2

theorem good_grid_products_eq {α : Type} [CommGroup α] [DecidableEq α]
    (U V S W : Finset α) (L : ℝ) :
    goodGridProducts U V S W L = Impl.Incidence.TypedGridProductPaths.goodGridProducts U V S W L := rfl

theorem card_good_grid_products_mul_le :
    ∀ {α : Type} [CommGroup α] [DecidableEq α] (U V S W : Finset α) (L : ℝ),
      U.Nonempty → V.Nonempty → 0 ≤ L →
      ((goodGridProducts U V S W L).card : ℝ) * ((U.card : ℝ) * (V.card : ℝ)) ≤
        L * (S.card : ℝ) ^ 3 :=
  Impl.Incidence.TypedGridProductPaths.card_good_grid_products_mul_le

end Targets.C06A4M6C
