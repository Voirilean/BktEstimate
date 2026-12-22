import BktEstimate.Specs.MainStatement
import BktEstimate.Impl.Combinatorics.SumsetFoundations
import BktEstimate.Impl.Combinatorics.BalogSzemerediGowers
import BktEstimate.Impl.Incidence.ProdSetAlgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Impl.Incidence.ConcentratedGridProductLabels

open Specs.MainStatement (prodset)

/-- If at least `|U||V| / (2K)` edges of a dense product graph `G ⊆ U ×ˢ V`
have their product labels in a small subset `T ⊆ S` satisfying
`|T|⁶ ≤ |S|³ |U|² |V|`, then multiplicative Balog--Szemerédi--Gowers and
Plünnecke--Ruzsa yield a large subset `W ⊆ V` with the cubic product bound. -/
theorem cubic_bound_of_concentrated_product_labels :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧
      ∀ {α : Type} [CommGroup α] [DecidableEq α]
        (U V : Finset α) (G : Finset (α × α)) (T : Finset α) (K : ℝ),
        let S := G.image fun p => p.1 * p.2
        G ⊆ U ×ˢ V → U.Nonempty → V.Nonempty → 1 ≤ K → T ⊆ S →
        (U.card : ℝ) * (V.card : ℝ) ≤
          (2 * K) * ((G.filter fun p => p.1 * p.2 ∈ T).card : ℝ) →
        (T.card : ℝ) ^ 6 ≤ (S.card : ℝ) ^ 3 * (U.card : ℝ) ^ 2 * (V.card : ℝ) →
        ∃ W ⊆ V, W.Nonempty ∧
          (W.card : ℝ) ≥ c * K ^ (-C) * (V.card : ℝ) ∧
          ((prodset W W).card : ℝ) ≤ C * K ^ C * (S.card : ℝ) ^ 3 /
            ((U.card : ℝ) * (V.card : ℝ)) := by
  obtain ⟨c₀, D, B, hc₀, hD, hB, hbsg⟩ :=
    Impl.Combinatorics.BalogSzemerediGowers.balog_szemeredi_gowers_mul
  let c : ℝ := c₀ * (2 : ℝ) ^ (-D)
  let M : ℝ := B ^ 2 / c₀ * (2 : ℝ) ^ (3 * D)
  let E : ℝ := 3 * D
  let C : ℝ := E + M + 1
  have hc : 0 < c := by dsimp [c]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hDE : D ≤ E := by dsimp [E]; linarith
  have hEC : E ≤ C := by dsimp [C]; linarith
  have hDC : D ≤ C := hDE.trans hEC
  have hMC : M ≤ C := by dsimp [C]; linarith
  have hC : 0 < C := by linarith
  refine ⟨c, C, hc, hC, ?_⟩
  intro α _ _ U V G T K S hG hU hV hK _hTS hGT_card hT_thresh
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have h2K1 : 1 ≤ 2 * K := by linarith
  have h2Kpos : 0 < 2 * K := by linarith
  let u : ℝ := U.card
  let v : ℝ := V.card
  let s : ℝ := S.card
  let t : ℝ := T.card
  have hu : 0 < u := Nat.cast_pos.mpr hU.card_pos
  have hv : 0 < v := Nat.cast_pos.mpr hV.card_pos
  have huv : 0 < u * v := mul_pos hu hv
  have hs : 0 ≤ s := by dsimp [s]; positivity
  let G_T : Finset (α × α) := G.filter fun p => p.1 * p.2 ∈ T
  have hG_T_sub : G_T ⊆ U ×ˢ V := (Finset.filter_subset _ G).trans hG
  have hG_T_density : (U.card : ℝ) * (V.card : ℝ) / (2 * K) ≤ (G_T.card : ℝ) :=
    (div_le_iff₀ h2Kpos).mpr (by simpa [G_T, mul_comm] using hGT_card)
  obtain ⟨U', _hU'sub, W, hWsub, hU', hW, hU'card, hWcard, hprod⟩ :=
    hbsg U V G_T (2 * K) hG_T_sub hU hV h2K1 hG_T_density
  have h2K_negD : (2 * K) ^ (-D) = (2 : ℝ) ^ (-D) * K ^ (-D) :=
    Real.mul_rpow (by norm_num) hKpos.le
  have hW_coeff : c * K ^ (-C) ≤ c₀ * (2 * K) ^ (-D) := calc
    c * K ^ (-C) = (c₀ * (2 : ℝ) ^ (-D)) * K ^ (-C) := rfl
    _ ≤ (c₀ * (2 : ℝ) ^ (-D)) * K ^ (-D) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hK (by linarith))
        (by positivity)
    _ = c₀ * ((2 : ℝ) ^ (-D) * K ^ (-D)) := by ring
    _ = c₀ * (2 * K) ^ (-D) := by rw [h2K_negD]
  refine ⟨W, hWsub, hW, (mul_le_mul_of_nonneg_right hW_coeff hv.le).trans hWcard, ?_⟩
  have hGT_img : (G_T.image fun p => p.1 * p.2) ⊆ T := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    exact (Finset.mem_filter.mp hp).2
  have hlabels : ((G_T.image fun p => p.1 * p.2).card : ℝ) ≤ t :=
    Nat.cast_le.mpr (Finset.card_le_card hGT_img)
  let q : ℝ := (2 * K) ^ D
  let a : ℝ := c₀ * (2 * K) ^ (-D) * u
  let x : ℝ := U'.card
  let p : ℝ := B * q * (t ^ 3 / (u * v))
  have hq : 0 < q := Real.rpow_pos_of_pos h2Kpos D
  have ha : 0 < a := mul_pos (mul_pos hc₀ (Real.rpow_pos_of_pos h2Kpos (-D))) hu
  have ha_eq : a = c₀ * q⁻¹ * u := by
    dsimp [a, q]
    rw [Real.rpow_neg h2Kpos.le]
  have hx : 0 < x := Nat.cast_pos.mpr hU'.card_pos
  have hax : a ≤ x := hU'card
  have hprod_le : ((prodset U' W).card : ℝ) ≤ p := by
    refine hprod.trans ?_
    dsimp [p, q, t, u, v]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlabels 3)
        (mul_nonneg hB.le hq.le)) huv.le
  have hgrowth : ((prodset U' W).card : ℝ) ≤ (p / x) * x := calc
    _ ≤ p := hprod_le
    _ = (p / x) * x := by field_simp [hx.ne']
  have hpr :=
    Impl.Combinatorics.SumsetFoundations.plunnecke_ruzsa_mul U' W (p / x) hU' hW hgrowth 2 0
  rw [Impl.Incidence.ProdSetAlgebra.iterProd_two_prodset, Nat.add_zero] at hpr
  have hq_cube : q ^ 3 = (2 : ℝ) ^ (3 * D) * K ^ E := by
    have hq' : q = (2 : ℝ) ^ D * K ^ D := by
      dsimp [q]
      exact Real.mul_rpow (by norm_num) hKpos.le
    have h2D : ((2 : ℝ) ^ D) ^ 3 = (2 : ℝ) ^ (3 * D) := calc
      ((2 : ℝ) ^ D) ^ 3 = (2 : ℝ) ^ D * (2 : ℝ) ^ D * (2 : ℝ) ^ D := by ring
      _ = (2 : ℝ) ^ (3 * D) := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1; ring
    have hKD : (K ^ D) ^ 3 = K ^ E := calc
      (K ^ D) ^ 3 = K ^ D * K ^ D * K ^ D := by ring
      _ = K ^ E := by
        rw [← Real.rpow_add hKpos, ← Real.rpow_add hKpos]
        dsimp [E]; congr 1; ring
    rw [hq', mul_pow, h2D, hKD]
  have hT_div : t ^ 6 / (u ^ 3 * v ^ 2) ≤ s ^ 3 / (u * v) := by
    rw [div_le_div_iff₀ (by positivity) huv]
    calc
      t ^ 6 * (u * v) ≤ (s ^ 3 * u ^ 2 * v) * (u * v) :=
        mul_le_mul_of_nonneg_right hT_thresh huv.le
      _ = s ^ 3 * (u ^ 3 * v ^ 2) := by ring
  have hcoeff : M * K ^ E ≤ C * K ^ C := calc
    M * K ^ E ≤ C * K ^ E :=
      mul_le_mul_of_nonneg_right hMC (Real.rpow_nonneg hKpos.le _)
    _ ≤ C * K ^ C :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hK hEC) hC.le
  calc
    ((prodset W W).card : ℝ) ≤ (p / x) ^ 2 * x := hpr
    _ = p ^ 2 / x := by
      field_simp [hx.ne']
      ring
    _ ≤ p ^ 2 / a := div_le_div_of_nonneg_left (sq_nonneg p) ha hax
    _ = (B ^ 2 / c₀ * q ^ 3) * (t ^ 6 / (u ^ 3 * v ^ 2)) := by
      rw [ha_eq]
      dsimp [p]
      field_simp [hc₀.ne', hq.ne', hu.ne', hv.ne']
      ring
    _ = (M * K ^ E) * (t ^ 6 / (u ^ 3 * v ^ 2)) := by
      rw [hq_cube]
      dsimp [M]
      ring
    _ ≤ (M * K ^ E) * (s ^ 3 / (u * v)) :=
      mul_le_mul_of_nonneg_left hT_div (mul_nonneg hM.le (Real.rpow_nonneg hKpos.le _))
    _ ≤ (C * K ^ C) * (s ^ 3 / (u * v)) :=
      mul_le_mul_of_nonneg_right hcoeff (div_nonneg (pow_nonneg hs 3) huv.le)
    _ = C * K ^ C * s ^ 3 / (u * v) := by ring

end Impl.Incidence.ConcentratedGridProductLabels
