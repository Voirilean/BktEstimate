import BktEstimate.Impl.Incidence.GridPopularSlice
import BktEstimate.Impl.Incidence.GridAdditiveRefinement
import BktEstimate.Impl.Incidence.GridTranslatedRefinement
import BktEstimate.Impl.Incidence.GridSumProductWindow
import BktEstimate.Impl.Incidence.ContradictionBounds

namespace Impl.Incidence.GridPowerSaving

/-- The normalized triples of BKT (15) have a fixed power saving.
The same exponent allows slack in the sizes of both coordinate sets. -/
theorem grid_power_saving :
    ∀ β : ℝ, 0 < β → β < 1 →
      ∃ η Q : ℝ, 0 < η ∧ 1 ≤ Q ∧
        ∀ (q : ℕ) [Fact q.Prime], Q ≤ (q : ℝ) →
        ∀ A B : Finset (ZMod q),
          (A.card : ℝ) ≤ (q : ℝ) ^ (β + η) →
          (B.card : ℝ) ≤ (q : ℝ) ^ (β + η) →
          ((Impl.Incidence.GridPopularSlice.collinearTriples A B).card : ℝ) <
            (q : ℝ) ^ (3 * β - η) := by
  intro β hβ hβ1
  obtain ⟨D, L₀, hD, hL₀, addStep⟩ :=
    Impl.Incidence.GridAdditiveRefinement.refine_with_popular_fibers
  obtain ⟨E, M₀, hE, _, mulStep⟩ :=
    Impl.Incidence.GridTranslatedRefinement.refine_with_small_sum_and_product
  obtain ⟨τ, Q, hτ, hQ, expandW⟩ :=
    Impl.Incidence.GridSumProductWindow.expansion_in_power_window β hβ hβ1
  -- The first constraint permits the translated refinement. The second
  -- keeps its total loss within the width of the sum-product window.
  have hDp : 0 < D := zero_lt_one.trans_le hD
  have hEp : 0 < E := zero_lt_one.trans_le hE
  let η := min (β / (6 * D)) (τ / (D * E))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have h₁ : η * (6 * D) ≤ β :=
    (le_div_iff₀ (by positivity : 0 < 6 * D)).mp (min_le_left _ _)
  have h₂ : η * (D * E) ≤ τ :=
    (le_div_iff₀ (mul_pos hDp hEp)).mp (min_le_right _ _)
  have hL₀p : 0 < L₀ := by linarith only [hL₀]
  obtain ⟨U, _, hu⟩ := Impl.Incidence.ContradictionBounds.eventual_rpow_bound
    (max L₀ M₀) η (hL₀p.trans_le (le_max_left _ _)) hη
  refine ⟨η, max Q U, hη, hQ.trans (le_max_left _ _), ?_⟩
  intro q _ hq A B hA hB
  obtain ⟨hqQ, hqU⟩ := max_le_iff.mp hq
  have hq1 := hQ.trans hqQ
  have hq0 := zero_lt_one.trans_le hq1
  let H := (q : ℝ) ^ β
  let L := (q : ℝ) ^ η
  let M := L ^ D
  have hH : 0 < H := Real.rpow_pos_of_pos hq0 _
  obtain ⟨hL, hM⟩ := max_le_iff.mp (hu q hqU)
  have hL1 : 1 ≤ L := le_trans (by linarith only [hL₀] : 1 ≤ L₀) hL
  have hLM : L ≤ M := calc
    L = L ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ M := Real.rpow_le_rpow_of_exponent_le hL1 hD
  have hLp : 0 < L := hL₀p.trans_le hL
  have hMp : 0 < M := hLp.trans_le hLM
  have hM6 : M ^ 6 ≤ H := by
    dsimp [M, L, H]
    rw [← Real.rpow_mul hq0.le, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    apply Real.rpow_le_rpow_of_exponent_le hq1
    norm_num
    linarith only [h₁]
  have hME : M ^ E ≤ (q : ℝ) ^ τ := by
    dsimp [M, L]
    rw [← Real.rpow_mul hq0.le, ← Real.rpow_mul hq0.le, mul_assoc]
    exact Real.rpow_le_rpow_of_exponent_le hq1 h₂
  -- Failure of the strict bound supplies the density in the additive step.
  have hscale : (q : ℝ) ^ (β + η) = L * H := by
    rw [add_comm, Real.rpow_add hq0]
  rw [hscale] at hA hB
  by_contra! hT
  have hdense : H ^ 3 ≤ L * ((GridPopularSlice.collinearTriples A B).card : ℝ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hT hLp.le)
    dsimp [H, L]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le, ← Real.rpow_add hq0]
    apply Real.rpow_le_rpow_of_exponent_le hq1
    norm_num
    linarith only
  obtain ⟨X, hXA, hX, hsum, hfib⟩ := addStep q A B H L hH hL hA hB hdense
  have hLH := mul_le_mul_of_nonneg_right hLM hH.le
  obtain ⟨W, hlo, hhi, hmax⟩ := mulStep q A B X H M hH (hM.trans hLM) hM6
    (hA.trans hLH) (hB.trans hLH) hXA hX hsum hfib
  -- The same W lies in the closed window and violates strict expansion.
  have hlow : (q : ℝ) ^ (β - τ) ≤ (W.card : ℝ) := by
    apply (mul_le_mul_left (Real.rpow_pos_of_pos hMp E)).mp
    refine le_trans ?_ hlo
    refine (mul_le_mul_of_nonneg_right hME (Real.rpow_nonneg hq0.le _)).trans ?_
    rw [← Real.rpow_add hq0, add_comm τ, sub_add_cancel]
  have hhigh : M ^ E * H ≤ (q : ℝ) ^ (β + τ) := by
    rw [Real.rpow_add hq0, mul_comm (M ^ E) H]
    exact mul_le_mul_of_nonneg_left hME hH.le
  exact (not_lt_of_ge (hmax.trans hhigh)) (expandW q hqQ W hlow (hhi.trans hhigh))

end Impl.Incidence.GridPowerSaving
