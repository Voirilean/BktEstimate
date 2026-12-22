import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Impl.Incidence.ContradictionBounds

/-- The threshold for absorbing a positive constant into a positive power. -/
theorem eventual_rpow_bound (K a : ℝ) (hK : 0 < K) (ha : 0 < a) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ x : ℝ, Q ≤ x → K ≤ x ^ a := by
  have hQ := Real.rpow_pos_of_pos hK a⁻¹
  refine ⟨K ^ a⁻¹, hQ, ?_⟩
  intro x hx
  calc
    K = (K ^ a⁻¹) ^ a := by
      rw [← Real.rpow_mul hK.le, inv_mul_cancel₀ ha.ne', Real.rpow_one]
    _ ≤ x ^ a := Real.rpow_le_rpow hQ.le hx ha.le

/-- A fixed positive exponent gap absorbs the constants uniformly, even when
the exponents vary with the error parameter in the grid estimates. -/
theorem eventual_mul_rpow_lt (C c δ : ℝ) (hC : 0 < C) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ Q : ℝ, 1 ≤ Q ∧ ∀ x : ℝ, Q ≤ x →
      ∀ u v : ℝ, u + δ ≤ v → C * x ^ u < c * x ^ v := by
  obtain ⟨Q, _, hQ⟩ :=
    eventual_rpow_bound (C / c + 1) δ (add_pos (div_pos hC hc) zero_lt_one) hδ
  refine ⟨max 1 Q, le_max_left _ _, ?_⟩
  intro x hx u v huv
  obtain ⟨hx1, hxQ⟩ := max_le_iff.mp hx
  have hx0 := zero_lt_one.trans_le hx1
  have hratio : C / c < x ^ δ := (lt_add_one _).trans_le (hQ x hxQ)
  calc
    C * x ^ u < (c * x ^ δ) * x ^ u :=
      mul_lt_mul_of_pos_right ((div_lt_iff₀' hc).mp hratio) (Real.rpow_pos_of_pos hx0 u)
    _ = c * x ^ (u + δ) := by rw [mul_assoc, ← Real.rpow_add hx0, add_comm δ u]
    _ ≤ c * x ^ v :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 huv) hc.le

end Impl.Incidence.ContradictionBounds
