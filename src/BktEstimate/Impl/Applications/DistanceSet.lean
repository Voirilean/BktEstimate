import BktEstimate.Specs.MainStatement
import BktEstimate.Impl.Applications.Distance.DistanceIncidences
import BktEstimate.Impl.Applications.Distance.UniformIncidenceWindow

namespace Impl.Applications.DistanceSet

open Specs.MainStatement

/-- The uniform incidence saving gives the same gain in the distance exponent.
The term from diagonal pairs is absorbed because the incidence exponent is at least one. -/
theorem theorem7_1 : Theorem7_1_Prop := by
  intro α₁ α₂ h₁ h₁₂ h₂
  obtain ⟨ε, C, hε, he, hC, hinc⟩ :=
    Impl.Applications.Distance.UniformIncidenceWindow.incidences_in_closed_window α₁ α₂ h₁ h₁₂ h₂
  have hC' : 0 < 1 + C := add_pos zero_lt_one hC
  refine ⟨ε, 1 / (1 + C), hε, one_div_pos.mpr hC', ?_⟩
  intro p hp hmod P hlo hhi
  let N := (P.card : ℝ)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  have hN : 1 ≤ N := (Real.one_le_rpow hp1 h₁.le).trans hlo
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hP : P.Nonempty := by
    apply Finset.card_pos.mp
    dsimp only [N] at hN0
    exact_mod_cast hN0
  obtain ⟨X, L, hX, hL, hcount⟩ :=
    Impl.Applications.Distance.DistanceIncidences.distance_set_incidence_bound p hmod P hP
  have hL' : L.card ≤ P.card := hL.le.trans (Nat.sub_le _ _)
  have hI := hinc p P.card X L hlo hhi (by exact_mod_cast hX.le) (by exact_mod_cast hL')
  have hdiag : N ≤ N ^ ((3 : ℝ) / 2 - ε) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hN (show (1 : ℝ) ≤ 3 / 2 - ε by linarith)
  have hcount' : N ^ 2 ≤ ((distanceSet P).card : ℝ) * (N + (projIncidences X L : ℝ)) := by
    dsimp only [N]
    exact_mod_cast hcount
  rw [div_mul_eq_mul_div, one_mul]
  apply (div_le_iff₀ hC').mpr
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hN0 ((3 : ℝ) / 2 - ε))
  calc
    N ^ ((1 : ℝ) / 2 + ε) * N ^ ((3 : ℝ) / 2 - ε) = N ^ 2 := by
      rw [← Real.rpow_add hN0, show (1 : ℝ) / 2 + ε + (3 / 2 - ε) = 2 by ring,
        Real.rpow_two]
    _ ≤ ((distanceSet P).card : ℝ) * (N + (projIncidences X L : ℝ)) := hcount'
    _ ≤ ((distanceSet P).card : ℝ) * (N ^ ((3 : ℝ) / 2 - ε) + C * N ^ ((3 : ℝ) / 2 - ε)) :=
      mul_le_mul_of_nonneg_left (add_le_add hdiag hI) (Nat.cast_nonneg _)
    _ = ((distanceSet P).card : ℝ) * (1 + C) * N ^ ((3 : ℝ) / 2 - ε) := by ring

end Impl.Applications.DistanceSet
