import BktEstimate.Specs.ResidualProductCounting

namespace Impl.Incidence.ResidualProducts.FourRowLabelSampling

open Finset Specs.ResidualProductCounting

private def rows {ι : Type} (A : Finset ι) :=
  (A ×ˢ A) ×ˢ (A ×ˢ A)

private lemma rows_card {ι : Type} (A : Finset ι) :
    ((rows A).card : ℝ) = (A.card : ℝ) ^ 4 := by
  simp only [rows, card_product, Nat.cast_mul]
  ring

private lemma sum_counts {α β : Type} [DecidableEq β]
    (s : Finset α) (t : Finset β) (F : α → Finset β) (h : ∀ a ∈ s, F a ⊆ t) :
    ∑ a ∈ s, ((F a).card : ℝ) =
      ∑ b ∈ t, ((s.filter fun a => b ∈ F a).card : ℝ) := by
  simp_rw [← sum_boole]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr (h a ha)]

-- Average the cost over the samples whose size meets the required threshold.
private lemma choose_sample {α : Type} (s : Finset α) (w c : α → ℝ) (y B m : ℝ)
    (hs : s.Nonempty) (hy : 0 < y) (hB : 0 < B)
    (hw : ∀ a ∈ s, w a ≤ y) (hc : ∀ a ∈ s, 0 ≤ c a)
    (hsize : 2 * (s.card : ℝ) * y ≤ B * ∑ a ∈ s, w a)
    (hcost : ∑ a ∈ s, c a ≤ (s.card : ℝ) * m) :
    ∃ a ∈ s, y ≤ B * w a ∧ c a ≤ B * m := by
  let G := s.filter fun a => y ≤ B * w a
  have hsp : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  have hm : 0 ≤ m := nonneg_of_mul_nonneg_right ((sum_nonneg hc).trans hcost) hsp
  have hbound : B * (∑ a ∈ s, w a) ≤ (s.card : ℝ) * y + (G.card : ℝ) * (B * y) := by
    calc
      _ ≤ ∑ a ∈ s, (y + if y ≤ B * w a then B * y else 0) := by
        rw [mul_sum]
        refine sum_le_sum fun a ha => ?_
        split_ifs with h
        · exact (mul_le_mul_of_nonneg_left (hw a ha) hB.le).trans (le_add_of_nonneg_left hy.le)
        · simpa using (le_of_not_ge h)
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hG : (s.card : ℝ) ≤ (G.card : ℝ) * B := by
    apply le_of_mul_le_mul_right _ hy
    linarith only [hsize, hbound]
  have hne : G.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero, zero_mul] at hG
    exact hsp.not_le hG
  have hsum : ∑ a ∈ G, c a ≤ ∑ _a ∈ G, B * m := by
    calc
      _ ≤ ∑ a ∈ s, c a :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a ha _ => hc a ha)
      _ ≤ (s.card : ℝ) * m := hcost
      _ ≤ (G.card : ℝ) * B * m := mul_le_mul_of_nonneg_right hG hm
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_assoc]
  obtain ⟨a, ha, hca⟩ := exists_le_of_sum_le hne hsum
  exact ⟨a, (mem_filter.mp ha).1, (mem_filter.mp ha).2, hca⟩

variable {ι β γ : Type} [DecidableEq ι] [DecidableEq β] [DecidableEq γ]

private def kept (Y : Finset β) (N : β → Finset ι) (q : (ι × ι) × (ι × ι)) :=
  Y.filter fun x => q ∈ rows (N x)

private lemma total_size (U : Finset ι) (Y : Finset β) (N : β → Finset ι) (K : ℝ)
    (hN : ∀ x ∈ Y, N x ⊆ U)
    (hd : ∀ x ∈ Y, (U.card : ℝ) ≤ (2 * K) * ((N x).card : ℝ)) :
    2 * ((rows U).card : ℝ) * (Y.card : ℝ) ≤
      (32 * K ^ 4) * ∑ q ∈ rows U, ((kept Y N q).card : ℝ) := by
  rw [sum_counts (rows U) Y (kept Y N) (fun _ _ => filter_subset _ _), mul_sum]
  calc
    _ = ∑ _x ∈ Y, 2 * (U.card : ℝ) ^ 4 := by
      rw [sum_const, nsmul_eq_mul, rows_card, mul_comm]
    _ ≤ _ := by
      refine sum_le_sum fun x hx => ?_
      have hs := product_subset_product (hN x hx) (hN x hx)
      have he : ((rows U).filter fun q => x ∈ kept Y N q) = rows (N x) := by
        simp only [kept, mem_filter, hx, true_and]
        rw [filter_mem_eq_inter]
        exact inter_eq_right.mpr (product_subset_product hs hs)
      rw [he, rows_card]
      calc
        _ ≤ 2 * (2 * K * ((N x).card : ℝ)) ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hd x hx) 4) (by norm_num)
        _ = _ := by ring

-- A sample seeing z belongs to the union indexed by ordered pairs with label z.
private lemma total_cost (U : Finset ι) (Y : Finset β) (N : β → Finset ι)
    (f : β × β → γ) (D : Finset γ) (hU : U.Nonempty) :
    (∑ q ∈ rows U, ((((kept Y N q ×ˢ kept Y N q).image f) ∩ D).card : ℝ)) ≤
      ((rows U).card : ℝ) * cappedFourthMoment U Y N f D := by
  let labels := fun q => ((kept Y N q ×ˢ kept Y N q).image f) ∩ D
  rw [sum_counts (rows U) D labels (fun _ _ => inter_subset_right),
    cappedFourthMoment, mul_sum]
  refine sum_le_sum fun z _ => ?_
  let P := (Y ×ˢ Y).filter fun p => f p = z
  let E := (rows U).filter fun q => z ∈ labels q
  have hu : (U.card : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast card_pos.mpr hU)
  rw [mul_min_of_nonneg _ _ (by positivity), mul_one]
  refine le_inf (by exact_mod_cast card_filter_le (rows U) (fun q => z ∈ labels q)) ?_
  have hsub : E ⊆ P.biUnion (fun p => rows (N p.1 ∩ N p.2)) := by
    intro q hq
    obtain ⟨p, hp, he⟩ := mem_image.mp (mem_inter.mp (mem_filter.mp hq).2).1
    obtain ⟨hx, hy⟩ := mem_product.mp hp
    obtain ⟨hxY, hxN⟩ := mem_filter.mp hx
    obtain ⟨hyY, hyN⟩ := mem_filter.mp hy
    refine mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_product.mpr ⟨hxY, hyY⟩, he⟩, ?_⟩
    simp only [rows, mem_product, mem_inter] at hxN hyN ⊢
    exact ⟨⟨⟨hxN.1.1, hyN.1.1⟩, ⟨hxN.1.2, hyN.1.2⟩⟩,
      ⟨⟨hxN.2.1, hyN.2.1⟩, ⟨hxN.2.2, hyN.2.2⟩⟩⟩
  calc
    (E.card : ℝ) ≤ ∑ p ∈ P, ((rows (N p.1 ∩ N p.2)).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ = _ := by
      rw [mul_sum, rows_card]
      refine sum_congr rfl fun p _ => ?_
      rw [rows_card, div_pow, mul_div_cancel₀ _ (pow_ne_zero 4 hu)]

theorem sample_four_rows (U : Finset ι) (Y : Finset β) (N : β → Finset ι) (K : ℝ)
    (f : β × β → γ) (D : Finset γ)
    (hU : U.Nonempty) (hY : Y.Nonempty) (hK : 1 ≤ K)
    (hN : ∀ x ∈ Y, N x ⊆ U)
    (hd : ∀ x ∈ Y, (U.card : ℝ) ≤ (2 * K) * ((N x).card : ℝ)) :
    ∃ W ⊆ Y, W.Nonempty ∧ (Y.card : ℝ) ≤ (32 * K ^ 4) * (W.card : ℝ) ∧
      ((((W ×ˢ W).image f) ∩ D).card : ℝ) ≤
        (32 * K ^ 4) * cappedFourthMoment U Y N f D := by
  have hΩ : (rows U).Nonempty := (hU.product hU).product (hU.product hU)
  have hy : 0 < (Y.card : ℝ) := by exact_mod_cast card_pos.mpr hY
  have hB : 0 < 32 * K ^ 4 := by positivity
  obtain ⟨q, _, hw, hc⟩ := choose_sample (rows U)
    (fun q => ((kept Y N q).card : ℝ))
    (fun q => ((((kept Y N q ×ˢ kept Y N q).image f) ∩ D).card : ℝ))
    (Y.card : ℝ) (32 * K ^ 4) (cappedFourthMoment U Y N f D) hΩ hy hB
    (fun q _ => Nat.cast_le.mpr (card_le_card (show kept Y N q ⊆ Y from filter_subset _ _)))
    (fun _ _ => by positivity) (total_size U Y N K hN hd) (total_cost U Y N f D hU)
  refine ⟨kept Y N q, filter_subset _ _, card_pos.mp ?_, hw, hc⟩
  have hp : 0 < ((kept Y N q).card : ℝ) := pos_of_mul_pos_right (hy.trans_le hw) hB.le
  exact_mod_cast hp

end Impl.Incidence.ResidualProducts.FourRowLabelSampling
