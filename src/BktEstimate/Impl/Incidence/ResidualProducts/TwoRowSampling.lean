import Mathlib.Tactic

namespace Impl.Incidence.ResidualProducts.TwoRowSampling

open scoped BigOperators

/-- Count incidences between labels and ordered pairs of their neighboring rows. -/
private lemma sum_two_rows {ι γ : Type*} [DecidableEq ι]
    (U : Finset ι) (Y : Finset γ) (F : γ → Finset ι) (hF : ∀ y ∈ Y, F y ⊆ U) :
    (∑ r ∈ U ×ˢ U, ((Y.filter fun y => r.1 ∈ F y ∧ r.2 ∈ F y).card : ℝ)) =
      ∑ y ∈ Y, ((F y).card : ℝ) ^ 2 := by
  classical
  have hfiber (y : γ) (hy : y ∈ Y) :
      (U ×ˢ U).filter (fun r => r.1 ∈ F y ∧ r.2 ∈ F y) = F y ×ˢ F y := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨And.right, fun h => ⟨⟨hF y hy h.1, hF y hy h.2⟩, h⟩⟩
  have hnat : (∑ r ∈ U ×ˢ U, (Y.filter fun y => r.1 ∈ F y ∧ r.2 ∈ F y).card) =
      ∑ y ∈ Y, (F y).card ^ 2 := by
    calc
      _ = ∑ y ∈ Y, ((U ×ˢ U).filter fun r => r.1 ∈ F y ∧ r.2 ∈ F y).card := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
      _ = _ := by
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [hfiber y hy, Finset.card_product, pow_two]
  exact_mod_cast hnat

/-- Among samples meeting the size cutoff, minimize the error count. -/
private lemma choose_sample {γ : Type*} (R : Finset γ) (hR : R.Nonempty)
    (size error : γ → ℝ) (x d B : ℝ) (hx : 0 < x) (hd : 0 < d) (hB : 0 ≤ B)
    (hcap : ∀ r ∈ R, size r ≤ x) (hnonneg : ∀ r ∈ R, 0 ≤ error r)
    (hmass : 2 * (R.card : ℝ) * x ≤ d * ∑ r ∈ R, size r)
    (herr : ∑ r ∈ R, error r ≤ (R.card : ℝ) * B) :
    ∃ r ∈ R, x ≤ d * size r ∧ error r ≤ d * B := by
  classical
  let T := R.filter fun r => x ≤ d * size r
  have hcount : (R.card : ℝ) ≤ d * (T.card : ℝ) := by
    have hupper : d * ∑ r ∈ R, size r ≤ (R.card : ℝ) * x + (T.card : ℝ) * (d * x) := calc
      _ = ∑ r ∈ R, d * size r := Finset.mul_sum ..
      _ ≤ ∑ r ∈ R, (x + if x ≤ d * size r then d * x else 0) := by
        refine Finset.sum_le_sum fun r hr => ?_
        by_cases h : x ≤ d * size r
        · rw [if_pos h]
          linarith only [mul_le_mul_of_nonneg_left (hcap r hr) hd.le, hx]
        · simpa only [if_neg h, add_zero] using (lt_of_not_ge h).le
      _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.sum_filter,
          Finset.sum_const, nsmul_eq_mul, T]
    apply (mul_le_mul_right hx).mp
    nlinarith only [hmass, hupper]
  have hRpos : (0 : ℝ) < R.card := Nat.cast_pos.mpr hR.card_pos
  have hTpos : (0 : ℝ) < T.card := pos_of_mul_pos_right (hRpos.trans_le hcount) hd.le
  obtain ⟨r, hr, hmin⟩ := T.exists_min_image error (Finset.card_pos.mp (Nat.cast_pos.mp hTpos))
  have hr' := Finset.mem_filter.mp hr
  refine ⟨r, hr'.1, hr'.2, (mul_le_mul_left hTpos).mp ?_⟩
  calc
    (T.card : ℝ) * error r = ∑ _ ∈ T, error r := by simp [nsmul_eq_mul]
    _ ≤ ∑ a ∈ T, error a := Finset.sum_le_sum fun a ha => hmin a ha
    _ ≤ ∑ a ∈ R, error a := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun a ha _ => hnonneg a ha)
    _ ≤ (R.card : ℝ) * B := herr
    _ ≤ (d * (T.card : ℝ)) * B := mul_le_mul_of_nonneg_right hcount hB
    _ = (T.card : ℝ) * (d * B) := by ring

theorem thin_low_codegrees
    {ι β : Type} [DecidableEq ι] [DecidableEq β]
    (U : Finset ι) (X : Finset β) (N : β → Finset ι) (K B : ℝ)
    (hU : U.Nonempty) (hX : X.Nonempty) (hK : 1 ≤ K) (hB : 0 ≤ B)
    (hN : ∀ x ∈ X, N x ⊆ U)
    (hdeg : ∀ x ∈ X, (U.card : ℝ) ≤ (2 * K) * ((N x).card : ℝ)) :
    ∃ W ⊆ X, W.Nonempty ∧
      (X.card : ℝ) ≤ (8 * K ^ 2) * (W.card : ℝ) ∧
      (((W ×ˢ W).filter fun p =>
        (((N p.1 ∩ N p.2).card : ℝ) ^ 2 * (X.card : ℝ) ^ 2 ≤
          (U.card : ℝ) ^ 2 * B)).card : ℝ) ≤ (8 * K ^ 2) * B := by
  classical
  let rows := U ×ˢ U
  let W (r : ι × ι) := X.filter fun y => r.1 ∈ N y ∧ r.2 ∈ N y
  let x : ℝ := X.card
  let d := 8 * K ^ 2
  have hx : 0 < x := Nat.cast_pos.mpr hX.card_pos
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hd : 0 < d := by dsimp [d]; positivity
  have hrows : (rows.card : ℝ) = (U.card : ℝ) ^ 2 := by
    simp [rows, Finset.card_product, pow_two]
  have hmass : 2 * (rows.card : ℝ) * x ≤ d * ∑ r ∈ rows, ((W r).card : ℝ) := calc
    _ = ∑ _ ∈ X, 2 * (U.card : ℝ) ^ 2 := by
      rw [hrows, Finset.sum_const, nsmul_eq_mul]
      exact mul_comm _ _
    _ ≤ ∑ y ∈ X, d * ((N y).card : ℝ) ^ 2 := by
      refine Finset.sum_le_sum fun y hy => ?_
      have hs := mul_self_le_mul_self (Nat.cast_nonneg U.card : (0 : ℝ) ≤ U.card) (hdeg y hy)
      dsimp only [d]
      nlinarith only [hs]
    _ = _ := by rw [show (∑ r ∈ rows, ((W r).card : ℝ)) = _ from sum_two_rows U X N hN,
          Finset.mul_sum]

  let common (p : β × β) := N p.1 ∩ N p.2
  let low (p : β × β) := ((common p).card : ℝ) ^ 2 * x ^ 2 ≤ (U.card : ℝ) ^ 2 * B
  let bad := (X ×ˢ X).filter low
  let error (r : ι × ι) : ℝ := ((W r ×ˢ W r).filter low).card
  have hcommon : ∀ p ∈ bad, common p ⊆ U := by
    intro p hp a ha
    exact hN p.1 (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1 (Finset.mem_inter.mp ha).1
  have hfiber (r : ι × ι) : (W r ×ˢ W r).filter low =
      bad.filter (fun p => r.1 ∈ common p ∧ r.2 ∈ common p) := by
    ext p
    simp only [W, bad, common, Finset.mem_filter, Finset.mem_product, Finset.mem_inter]
    tauto
  have hbad : (bad.card : ℝ) ≤ x ^ 2 := calc
    _ ≤ ((X ×ˢ X).card : ℝ) := by exact_mod_cast (Finset.card_le_card (Finset.filter_subset low (X ×ˢ X)))
    _ = _ := by simp [x, Finset.card_product, pow_two]
  have herr : ∑ r ∈ rows, error r ≤ (rows.card : ℝ) * B := by
    have hsum : ∑ r ∈ rows, error r = ∑ p ∈ bad, ((common p).card : ℝ) ^ 2 := by
      simpa only [error, hfiber] using sum_two_rows U bad common hcommon
    rw [hsum, hrows]
    apply (mul_le_mul_right (sq_pos_of_pos hx)).mp
    calc
      _ = ∑ p ∈ bad, ((common p).card : ℝ) ^ 2 * x ^ 2 := Finset.sum_mul ..
      _ ≤ ∑ _ ∈ bad, (U.card : ℝ) ^ 2 * B := Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2
      _ = (bad.card : ℝ) * ((U.card : ℝ) ^ 2 * B) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ x ^ 2 * ((U.card : ℝ) ^ 2 * B) := mul_le_mul_of_nonneg_right hbad (by positivity)
      _ = (U.card : ℝ) ^ 2 * B * x ^ 2 := mul_comm _ _
  obtain ⟨r, _, hsize, herror⟩ := choose_sample rows (hU.product hU)
    (fun r => ((W r).card : ℝ)) error x d B hx hd hB
    (fun r _ => Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ X) : (W r).card ≤ X.card))
    (fun r _ => Nat.cast_nonneg _) hmass herr
  have hWpos : (0 : ℝ) < (W r).card := pos_of_mul_pos_right (hx.trans_le hsize) hd.le
  exact ⟨W r, Finset.filter_subset _ _, Finset.card_pos.mp (Nat.cast_pos.mp hWpos), hsize, herror⟩

end Impl.Incidence.ResidualProducts.TwoRowSampling
