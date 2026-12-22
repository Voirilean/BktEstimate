import BktEstimate.Specs.MainStatement
import BktEstimate.Impl.Incidence.GridSumProduct
import BktEstimate.Impl.Incidence.CollinearTriples

namespace Impl.Applications.Distance.LocalIncidenceWindow

open Specs.MainStatement

/-- The gap between the losses Kε and Kη pays for moving the scale
in opposite directions in the two estimates (14) and (15). -/
private lemma choose_window {α K η ε : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hK : 0 < K) (hη : 0 < η) (hε : 0 < ε) (hcap : K * η ≤ 1 / 2)
    (hgap : ε ≤ η / 2) :
    ∃ s t : ℝ, 0 < s ∧ s < α ∧ α < t ∧ t < 2 ∧
      t * (1 / 2 + K * ε) ≤ α * (1 / 2 + K * η) ∧
      α * (3 / 2 - K * η) ≤ s * (3 / 2 - K * ε) := by
  let τ := min (α * (K * η) / 4) ((2 - α) / 2)
  have hτ : 0 < τ := lt_min (by positivity) (by linarith only [hα2])
  have hτ₁ : τ ≤ α * (K * η) / 4 := min_le_left _ _
  have hτ₂ : τ ≤ (2 - α) / 2 := min_le_right _ _
  have hk : K * ε ≤ K * (η / 2) := mul_le_mul_of_nonneg_left hgap hK.le
  have hsmall : K * ε ≤ 1 / 2 := by linarith only [hk, hcap]
  have hpay : 2 * τ + α * (K * ε) ≤ α * (K * η) := by
    linarith only [hτ₁, mul_le_mul_of_nonneg_left hk hα.le]
  refine ⟨α - τ, α + τ, ?_, sub_lt_self _ hτ, lt_add_of_pos_right _ hτ, ?_, ?_, ?_⟩
  · linarith only [hα, hτ₁, mul_le_mul_of_nonneg_left hcap hα.le]
  · linarith only [hα2, hτ₂]
  · linarith only [hτ, hpay, mul_le_mul_of_nonneg_left hsmall hτ.le]
  · linarith only [hτ, hpay, mul_pos hτ (mul_pos hK hε)]

/-- BKT §§6–7. Extract the grid at scale N, but apply the sum-product
obstruction at a fixed central exponent α. -/
theorem incidences_in_local_window :
    ∀ α : ℝ, 0 < α → α < 2 →
      ∃ s t ε C : ℝ, 0 < s ∧ s < α ∧ α < t ∧ t < 2 ∧
        0 < ε ∧ ε ≤ 1 / 2 ∧ 0 < C ∧
        ∀ (q : ℕ) [Fact q.Prime] (N : ℝ)
          (X : Finset (ProjPoint (ZMod q))) (L : Finset (ProjLine (ZMod q))),
          (q : ℝ) ^ s ≤ N → N ≤ (q : ℝ) ^ t →
          (X.card : ℝ) ≤ N → (L.card : ℝ) ≤ N →
          (projIncidences X L : ℝ) ≤ C * N ^ ((3 : ℝ) / 2 - ε) := by
  intro α hα hα2
  obtain ⟨C₀, K, c₁, C₁, εD, hC₀, hK, hc₁, hC₁, hεD, extract⟩ :=
    Impl.Incidence.CollinearTriples.collinear_triples_from_high_incidences
  obtain ⟨εA, Q₀, hεA, _, obstruct⟩ :=
    Impl.Incidence.GridSumProduct.grid_collinearity_contradiction α K c₁ C₁ hα hα2 hK hc₁ hC₁
  let η := min εA ((1 / 2) / K)
  have hη : 0 < η := lt_min hεA (by positivity)
  have hcap : K * η ≤ 1 / 2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hK).mp (min_le_right _ _)
  let ε := min εD (min (η / 2) (1 / 2))
  have hε : 0 < ε := lt_min hεD (lt_min (by positivity) (by norm_num))
  have hsmall : ε ≤ min (η / 2) (1 / 2) := min_le_right _ _
  obtain ⟨hgap, he⟩ := le_min_iff.mp hsmall
  obtain ⟨s, t, hs, hsα, hαt, ht, hupper, hlower⟩ :=
    choose_window hα hα2 hK hη hε hcap hgap
  obtain ⟨N₀, _, large⟩ := extract ε hε (min_le_left _ _)
  let C := max C₀ (max N₀ (Q₀ ^ t))
  have hC₀C : C₀ ≤ C := le_max_left _ _
  have hC : 0 < C := hC₀.trans_le hC₀C
  refine ⟨s, t, ε, C, hs, hsα, hαt, ht, hε, he, hC, ?_⟩
  intro q _ N P L hlo hhi hP hL
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast (Fact.out : q.Prime).one_le
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hN : 1 ≤ N := (Real.one_le_rpow hq hs.le).trans hlo
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  by_cases hNC : N ≤ C
  · -- The product bound covers both small fields and small scales.
    have hpow : N ≤ N ^ ((3 : ℝ) / 2 - ε) := by
      have hge : 1 ≤ (3 : ℝ) / 2 - ε := by linarith only [he]
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN hge
    have hcount : projIncidences P L ≤ P.card * L.card := by
      classical
      unfold projIncidences
      exact (Finset.card_filter_le _ _).trans_eq (Finset.card_product _ _)
    calc
      (projIncidences P L : ℝ) ≤ (P.card : ℝ) * (L.card : ℝ) := by exact_mod_cast hcount
      _ ≤ C * N ^ ((3 : ℝ) / 2 - ε) :=
        mul_le_mul (hP.trans hNC) (hL.trans hpow) (Nat.cast_nonneg _) hC.le
  · have hbig : max N₀ (Q₀ ^ t) ≤ N := (le_max_right C₀ _).trans (le_of_not_ge hNC)
    obtain ⟨hN₀, hQpow⟩ := max_le_iff.mp hbig
    have hQ : Q₀ ≤ (q : ℝ) := by
      by_contra! hlt
      exact (Real.rpow_lt_rpow hq0 hlt (hα.trans hαt)).not_le (hQpow.trans hhi)
    by_contra! hI
    have hhigh : C₀ * N ^ ((3 : ℝ) / 2 - ε) ≤ (projIncidences P L : ℝ) :=
      (mul_le_mul_of_nonneg_right hC₀C (Real.rpow_nonneg hN0 _)).trans hI.le
    obtain ⟨A, B, hA, hB, hT⟩ := large N P L hN₀ hP hL hhigh
    have hsize : C₁ * N ^ ((1 : ℝ) / 2 + K * ε) ≤
        C₁ * ((q : ℝ) ^ α) ^ ((1 : ℝ) / 2 + K * η) := by
      apply mul_le_mul_of_nonneg_left _ hC₁.le
      refine (Real.rpow_le_rpow hN0 hhi (by positivity)).trans ?_
      rw [← Real.rpow_mul hq0, ← Real.rpow_mul hq0]
      exact Real.rpow_le_rpow_of_exponent_le hq hupper
    have htriple : c₁ * ((q : ℝ) ^ α) ^ ((3 : ℝ) / 2 - K * η) ≤
        c₁ * N ^ ((3 : ℝ) / 2 - K * ε) := by
      have hp : 0 ≤ (3 : ℝ) / 2 - K * ε := by
        linarith only [hcap, mul_le_mul_of_nonneg_left hgap hK.le]
      apply mul_le_mul_of_nonneg_left _ hc₁.le
      refine le_trans ?_ (Real.rpow_le_rpow (Real.rpow_nonneg hq0 _) hlo hp)
      rw [← Real.rpow_mul hq0, ← Real.rpow_mul hq0]
      exact Real.rpow_le_rpow_of_exponent_le hq hlower
    exact (obstruct η hη (min_le_left _ _) q hQ A B (hA.trans hsize)
      (hB.trans hsize)).not_le (htriple.trans hT)

end Impl.Applications.Distance.LocalIncidenceWindow
