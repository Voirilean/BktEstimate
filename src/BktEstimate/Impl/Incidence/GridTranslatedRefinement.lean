import BktEstimate.Specs.MainStatement
import BktEstimate.Impl.Incidence.GridPopularSlice
import BktEstimate.Impl.Incidence.PopularAbscissa
import BktEstimate.Impl.Incidence.GridMultiplicativeProduct
import Mathlib.Tactic

namespace Impl.Incidence.GridTranslatedRefinement

/-- The total guaranteed fiber mass pays for the discarded diagonal and
gives the density needed for multiplicative extraction at scale M⁴. -/
private theorem slice_estimates {H M a b x : ℝ} (hH : 0 < H) (hM2 : 2 ≤ M)
    (hscale : M ^ 6 ≤ H) (ha : 0 < a)
    (hA : a ≤ M * H) (hB : b ≤ M * H) (hX : H ≤ M * x) :
    4 * b * a ≤ x * (H ^ 2 / M) ∧
    ∀ g : ℝ, 0 ≤ g → (3 / 4 : ℝ) * x * (H ^ 2 / M) / a ≤ g →
      H ^ 2 ≤ M ^ 4 * g := by
  have hM : 0 < M := by linarith
  have hmass : H ^ 3 ≤ M ^ 2 * (x * (H ^ 2 / M)) := calc
    H ^ 3 = H * H ^ 2 := by ring
    _ ≤ (M * x) * H ^ 2 := mul_le_mul_of_nonneg_right hX (sq_nonneg _)
    _ = M ^ 2 * (x * (H ^ 2 / M)) := by
      field_simp
      ring
  constructor
  · have h4 : 4 * M ^ 4 ≤ H := calc
      4 * M ^ 4 ≤ M ^ 2 * M ^ 4 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = M ^ 6 := by ring
      _ ≤ H := hscale
    apply (mul_le_mul_left (sq_pos_of_pos hM)).mp
    calc
      M ^ 2 * (4 * b * a) ≤ M ^ 2 * (4 * (M * H) * (M * H)) := by gcongr
      _ = (4 * M ^ 4) * H ^ 2 := by ring
      _ ≤ H * H ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
      _ = H ^ 3 := by ring
      _ ≤ _ := hmass
  · intro g hg hpop
    have hedge := (div_le_iff₀ ha).mp hpop
    apply (mul_le_mul_right hH).mp
    calc
      H ^ 2 * H = 1 * H ^ 3 := by ring
      _ ≤ (3 / 4 * M) * (M ^ 2 * (x * (H ^ 2 / M))) :=
        mul_le_mul (by linarith) hmass (by positivity) (by positivity)
      _ = M ^ 3 * (3 / 4 * x * (H ^ 2 / M)) := by ring
      _ ≤ M ^ 3 * (g * a) := mul_le_mul_of_nonneg_left hedge (by positivity)
      _ ≤ M ^ 3 * (g * (M * H)) := by gcongr
      _ = M ^ 4 * g * H := by ring

/-- BKT, Theorem 6.2 after (18). Keep the additive bound on the same
translated subset on which the multiplicative bound holds. -/
theorem refine_with_small_sum_and_product :
    ∃ E M₀ : ℝ, 1 ≤ E ∧ 2 ≤ M₀ ∧
      ∀ (q : ℕ) [Fact q.Prime] (A B X : Finset (ZMod q)) (H M : ℝ),
        0 < H → M₀ ≤ M → M ^ 6 ≤ H →
        (A.card : ℝ) ≤ M * H → (B.card : ℝ) ≤ M * H →
        X ⊆ A → H ≤ M * (X.card : ℝ) →
        ((Specs.MainStatement.sumset X X).card : ℝ) ≤ M * H →
        (∀ x ∈ X, H ^ 2 ≤ M * ((Impl.Incidence.GridPopularSlice.fiber A B x).card : ℝ)) →
        ∃ W : Finset (ZMod q), H ≤ M ^ E * (W.card : ℝ) ∧
          (W.card : ℝ) ≤ M ^ E * H ∧
          max ((Specs.MainStatement.sumset W W).card : ℝ)
            ((Specs.MainStatement.prodset W W).card : ℝ) ≤ M ^ E * H := by
  obtain ⟨c, C, hc, hC, extract⟩ := Impl.Incidence.GridMultiplicativeProduct.extract_translated
  have hE : 1 ≤ 4 * C + 1 := by linarith
  refine ⟨4 * C + 1, max 2 (max C (1 / c)), hE, le_max_left _ _, ?_⟩
  intro q hq A B X H M hH hM₀ hscale hA hB hXA hX hsum hfiber
  obtain ⟨hM2, hconst⟩ := max_le_iff.mp hM₀
  obtain ⟨hCM, hcinv⟩ := max_le_iff.mp hconst
  have hM1 : 1 ≤ M := by linarith
  have hM : 0 < M := zero_lt_one.trans_le hM1
  have hx : 0 < (X.card : ℝ) := pos_of_mul_pos_right (hH.trans_le hX) hM.le
  have ha : 0 < (A.card : ℝ) := hx.trans_le (Nat.cast_le.mpr (Finset.card_le_card hXA))
  obtain ⟨hdiag, hdensity⟩ :=
    slice_estimates hH hM2 hscale ha hA hB hX
  obtain ⟨x₀, hx₀, hpop⟩ := Impl.Incidence.PopularAbscissa.popular_abscissa A X B (H ^ 2 / M)
    (Finset.card_pos.mp (Nat.cast_pos.mp ha)) (by positivity)
    (fun x hx' => (div_le_iff₀ hM).mpr (by rw [mul_comm]; exact hfiber x hx')) hdiag
  have hK : M ≤ M ^ 4 := calc
    M = M * 1 := (mul_one M).symm
    _ ≤ M * M ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ hM1) hM.le
    _ = M ^ 4 := by ring
  have hKH := mul_le_mul_of_nonneg_right hK hH.le
  obtain ⟨W, hW, _, _, hsize, hprod, hsumW⟩ :=
    extract q A X B x₀ H (M ^ 4) hXA hx₀ hH (hM1.trans hK)
      (hA.trans hKH) (hB.trans hKH) (hdensity _ (Nat.cast_nonneg _) hpop)

  -- One extra power of M absorbs both constant factors.
  have hpow : M ^ (4 * C + 1) = M * (M ^ (4 : ℕ)) ^ C := by
    rw [Real.rpow_add hM, Real.rpow_one, mul_comm, ← Real.rpow_natCast M 4,
      ← Real.rpow_mul hM.le]
    norm_num
  have hMH : M * H ≤ M ^ (4 * C + 1) * H := by
    apply mul_le_mul_of_nonneg_right _ hH.le
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hM1 hE
  refine ⟨W, ?_, ?_, max_le (hsumW.trans (hsum.trans hMH)) ?_⟩
  · have hKpos : 0 < M ^ 4 := by positivity
    calc
      H = 1 * H := (one_mul _).symm
      _ ≤ M * c * H := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hcinv) hH.le
      _ = M ^ (4 * C + 1) * (c * (M ^ (4 : ℕ)) ^ (-C) * H) := by
        rw [hpow, Real.rpow_neg hKpos.le]
        field_simp [(Real.rpow_pos_of_pos hKpos C).ne']
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsize (by positivity)
  · have hcard : W.card ≤ A.card := (Finset.card_le_card hW).trans
      (Finset.card_image_le.trans (Finset.card_le_card hXA))
    exact (Nat.cast_le.mpr hcard).trans (hA.trans hMH)
  · rw [hpow]
    exact hprod.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCM (by positivity)) hH.le)

end Impl.Incidence.GridTranslatedRefinement
