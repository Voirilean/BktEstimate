import BktEstimate.Specs.ResidualProductCounting
import BktEstimate.Impl.Incidence.TypedGridProductPaths

namespace Impl.Incidence.ResidualProducts.AmbientTripleFibers

open Finset Specs.ResidualProductCounting

theorem card_large_triple_fibers :
    ∀ {α : Type} [CommGroup α] [DecidableEq α] (U V S D : Finset α) (L : ℝ),
      U.Nonempty → V.Nonempty → 0 ≤ L →
      ((D.filter fun z =>
        ((U.card : ℝ) * (V.card : ℝ)) ^ 2 ≤
          L * (S.card : ℝ) ^ 2 * (tripleMultiplicity U V S z : ℝ)).card : ℝ) *
        ((U.card : ℝ) * (V.card : ℝ)) ≤ L * (S.card : ℝ) ^ 3 := by
  intro α _ _ U V S D L hU hV hL
  let uv : ℝ := (U.card : ℝ) * (V.card : ℝ)
  let s : ℝ := S.card
  let Q := D.filter fun z => uv ^ 2 ≤ L * s ^ 2 * (tripleMultiplicity U V S z : ℝ)
  have huv : 0 < uv :=
    mul_pos (Nat.cast_pos.mpr hU.card_pos) (Nat.cast_pos.mpr hV.card_pos)
  have htotal : ∑ z ∈ Q, tripleMultiplicity U V S z ≤ (U ×ˢ (V ×ˢ S)).card := by
    unfold tripleMultiplicity
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le _ _
  have hsum : ∑ z ∈ Q, (tripleMultiplicity U V S z : ℝ) ≤ uv * s := by
    have hc : ((U ×ˢ (V ×ˢ S)).card : ℝ) = uv * s := by
      simp [uv, s, card_product, mul_assoc]
    rw [← hc]
    exact_mod_cast htotal
  change (Q.card : ℝ) * uv ≤ L * s ^ 3
  apply (mul_le_mul_right huv).mp
  calc
    (Q.card : ℝ) * uv * uv = ∑ _z ∈ Q, uv ^ 2 := by
      rw [sum_const, nsmul_eq_mul, sq, mul_assoc]
    _ ≤ ∑ z ∈ Q, L * s ^ 2 * (tripleMultiplicity U V S z : ℝ) :=
      sum_le_sum fun _ hz => (mem_filter.mp hz).2
    _ = L * s ^ 2 * ∑ z ∈ Q, (tripleMultiplicity U V S z : ℝ) := by rw [mul_sum]
    _ ≤ L * s ^ 2 * (uv * s) := mul_le_mul_of_nonneg_left hsum (mul_nonneg hL (sq_nonneg s))
    _ = L * s ^ 3 * uv := by ring

theorem grid_paths_le_tripleMultiplicity :
    ∀ {α : Type} [CommGroup α] [DecidableEq α] (U V S : Finset α) (x y : α),
      (Impl.Incidence.TypedGridProductPaths.gridProductPaths U V S x y).card ≤
        tripleMultiplicity U V S (x * y) := by
  intro α _ _ U V S x y
  unfold Impl.Incidence.TypedGridProductPaths.gridProductPaths tripleMultiplicity
  apply card_le_card_of_injOn (fun p : α × α => (p.1 / x, p.1 / p.2, p.2 * y))
  · intro p hp
    obtain ⟨_, hu, hv, hs⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hu, mem_product.mpr ⟨hv, hs⟩⟩, ?_⟩
    change (p.1 / p.2) * (p.2 * y) / (p.1 / x) = x * y
    simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  · intro p _ q _ he
    have h₁ := congrArg (fun t : α × α × α => t.1 * x) he
    have h₂ := congrArg (fun t : α × α × α => t.2.2 / y) he
    exact Prod.ext (by simpa using h₁) (by simpa using h₂)

end Impl.Incidence.ResidualProducts.AmbientTripleFibers
