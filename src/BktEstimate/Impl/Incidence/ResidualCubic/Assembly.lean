import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace Impl.Incidence.ResidualCubic.Assembly

/-- The real-arithmetic absorption core of the residual cubic bound. -/
def Statement : Prop :=
  ∀ (u v w s wwr uu K E : ℝ),
    0 < u → 0 < v → 1 ≤ K → 0 < E → 0 ≤ uu → 0 ≤ wwr →
    v ≤ 4 * K * w →
    wwr * u ^ 2 ≤ 16 * K ^ 2 * s ^ 2 * uu →
    uu ≤ K ^ E * s * u / v →
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧
      w ≥ c * K ^ (-C) * v ∧
      wwr * u * v ≤ C * K ^ C * s ^ 3

theorem absorption_core : Statement := by
  intro u v w s wwr uu K E hu hv hK hE huu hwwr hv_le hwwr_le huu_le
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hKEpos : 0 < K ^ E := Real.rpow_pos_of_pos hKpos E
  have hs_nonneg : 0 ≤ s := by
    have h : 0 ≤ K ^ E * s * u / v := le_trans huu huu_le
    have hden : 0 < K ^ E * u / v := div_pos (mul_pos hKEpos hu) hv
    rw [show K ^ E * s * u / v = (K ^ E * u / v) * s by ring] at h
    exact nonneg_of_mul_nonneg_right h hden
  let c : ℝ := 1 / 4
  let C : ℝ := max (E + 2) 16
  refine ⟨c, C, ?_, ?_, ?_, ?_⟩
  · dsimp [c]; norm_num
  · dsimp [C]
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 16) (le_max_right _ _)
  · have hC_ge_one : (1 : ℝ) ≤ C := by
      dsimp [C]
      exact le_trans (by norm_num : (1 : ℝ) ≤ 16) (le_max_right _ _)
    have hexp : -C ≤ -(1 : ℝ) := neg_le_neg hC_ge_one
    have hKpow_le : K ^ (-C) ≤ K ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hK hexp
    have hKpow_neg_one : K ^ (-(1 : ℝ)) = K⁻¹ := by
      rw [Real.rpow_neg hKpos.le, Real.rpow_one]
    have hKpow_le' : K ^ (-C) ≤ K⁻¹ := by
      simpa [hKpow_neg_one] using hKpow_le
    have hv_le' : v ≤ w * (4 * K) := by nlinarith [hv_le]
    have hw_ge : v / (4 * K) ≤ w :=
      (div_le_iff₀ (show 0 < 4 * K by positivity)).mpr hv_le'
    dsimp [c]
    calc
      (1 / 4 : ℝ) * K ^ (-C) * v ≤ (1 / 4 : ℝ) * K⁻¹ * v := by gcongr
      _ = v / (4 * K) := by field_simp
      _ ≤ w := hw_ge
  · have hC_ge_16 : (16 : ℝ) ≤ C := by dsimp [C]; exact le_max_right _ _
    have hC_ge_E2 : E + 2 ≤ C := by dsimp [C]; exact le_max_left _ _
    have hKpow_E2_le : K ^ (E + 2) ≤ K ^ C :=
      Real.rpow_le_rpow_of_exponent_le hK hC_ge_E2
    have hvu_pos : 0 < v / u := div_pos hv hu
    have h1 := mul_le_mul_of_nonneg_right hwwr_le hvu_pos.le
    have hleft : wwr * u ^ 2 * (v / u) = wwr * u * v := by
      field_simp [ne_of_gt hu]
      ring
    have hright : (16 * K ^ 2 * s ^ 2 * uu) * (v / u) =
        16 * K ^ 2 * s ^ 2 * (uu * v / u) := by ring
    rw [hleft, hright] at h1
    have h2 := mul_le_mul_of_nonneg_right huu_le hvu_pos.le
    have h2right : (K ^ E * s * u / v) * (v / u) = K ^ E * s := by
      field_simp [ne_of_gt hu, ne_of_gt hv]
    rw [h2right] at h2
    have h2' : uu * v / u ≤ K ^ E * s := by
      convert h2 using 1
      ring
    have hs2_nonneg : 0 ≤ 16 * K ^ 2 * s ^ 2 := by positivity
    have h3 : wwr * u * v ≤ 16 * K ^ 2 * s ^ 2 * (K ^ E * s) := by
      exact h1.trans (mul_le_mul_of_nonneg_left h2' hs2_nonneg)
    have hK2 : K ^ 2 = K ^ (2 : ℝ) := by norm_cast
    have hpow_combine : K ^ 2 * K ^ E = K ^ (E + 2) := by
      rw [hK2, ← Real.rpow_add hKpos]
      ring_nf
    have h3' : wwr * u * v ≤ 16 * K ^ (E + 2) * s ^ 3 := by
      calc
        wwr * u * v ≤ 16 * K ^ 2 * s ^ 2 * (K ^ E * s) := h3
        _ = 16 * (K ^ 2 * K ^ E) * s ^ 3 := by ring
        _ = 16 * K ^ (E + 2) * s ^ 3 := by rw [hpow_combine]
    have hs3_nonneg : 0 ≤ s ^ 3 := pow_nonneg hs_nonneg 3
    calc
      wwr * u * v ≤ 16 * K ^ (E + 2) * s ^ 3 := h3'
      _ ≤ C * K ^ C * s ^ 3 := by
        gcongr

end Impl.Incidence.ResidualCubic.Assembly
