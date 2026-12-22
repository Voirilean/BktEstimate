import BktEstimate.Specs.MainStatement
import BktEstimate.Impl.Incidence.GridSumProduct
import BktEstimate.Impl.Incidence.CollinearTriples

namespace Impl.Incidence.Theorem6_2

open Specs.MainStatement

/-- BKT Theorem 6.2. The grid extracted from an excessive incidence
count would violate the sum-product bound for the triples in (15). -/
theorem theorem6_2 : Theorem6_2_Prop := by
  intro α hα hα2
  obtain ⟨C₀, K, c₁, C₁, εD, hC₀, hK, hc₁, hC₁, hεD, extract⟩ :=
    Impl.Incidence.CollinearTriples.collinear_triples_from_high_incidences
  obtain ⟨εA, Q₀, hεA, _, obstruct⟩ :=
    Impl.Incidence.GridSumProduct.grid_collinearity_contradiction α K c₁ C₁ hα hα2 hK hc₁ hC₁
  -- Fix the saving before choosing the extraction threshold.
  let ε := min (min εD εA) (1 / 2)
  have hε : 0 < ε := lt_min (lt_min hεD hεA) (by norm_num)
  have hsmall : ε ≤ min εD εA := min_le_left _ _
  obtain ⟨N₀, _, large⟩ := extract ε hε (hsmall.trans (min_le_left _ _))
  let C := max C₀ (max N₀ (Q₀ ^ α))
  have hC₀C : C₀ ≤ C := le_max_left _ _
  have hC : 0 < C := hC₀.trans_le hC₀C
  refine ⟨ε, C, hε, hC, ?_⟩
  intro q _ P L hP hL
  let N := (q : ℝ) ^ α
  by_cases hNC : N ≤ C
  · -- The product bound covers both small-field and small-scale cases.
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast (Fact.out : q.Prime).one_le
    have hN : 1 ≤ N := Real.one_le_rpow hq hα.le
    have hs : 1 ≤ (3 : ℝ) / 2 - ε := by
      have he : ε ≤ 1 / 2 := min_le_right _ _
      linarith only [he]
    have hpow : N ≤ N ^ ((3 : ℝ) / 2 - ε) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN hs
    have hcount : projIncidences P L ≤ P.card * L.card := by
      classical
      unfold projIncidences
      exact (Finset.card_filter_le _ _).trans_eq (Finset.card_product _ _)
    calc
      (projIncidences P L : ℝ) ≤ (P.card : ℝ) * (L.card : ℝ) := by exact_mod_cast hcount
      _ ≤ C * N ^ ((3 : ℝ) / 2 - ε) :=
        mul_le_mul (hP.trans hNC) (hL.trans hpow) (Nat.cast_nonneg _) hC.le
  · have hbig : max N₀ (Q₀ ^ α) ≤ N := (le_max_right C₀ _).trans (le_of_not_ge hNC)
    obtain ⟨hN₀, hQpow⟩ := max_le_iff.mp hbig
    have hQ : Q₀ ≤ (q : ℝ) := by
      by_contra! hlt
      exact (Real.rpow_lt_rpow (Nat.cast_nonneg q) hlt hα).not_le hQpow
    have hN : 0 ≤ N := Real.rpow_nonneg (Nat.cast_nonneg q) _
    by_contra! hI
    have hhigh : C₀ * N ^ ((3 : ℝ) / 2 - ε) ≤ (projIncidences P L : ℝ) :=
      (mul_le_mul_of_nonneg_right hC₀C (Real.rpow_nonneg hN _)).trans hI.le
    obtain ⟨A, B, hA, hB, hT⟩ := large N P L hN₀ hP hL hhigh
    exact (obstruct ε hε (hsmall.trans (min_le_right _ _)) q hQ A B hA hB).not_le hT

end Impl.Incidence.Theorem6_2
