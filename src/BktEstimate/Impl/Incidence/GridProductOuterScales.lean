import BktEstimate.Specs.MainStatement
import BktEstimate.Impl.Combinatorics.SumsetFoundations
import BktEstimate.Impl.Combinatorics.BalogSzemerediGowers
import BktEstimate.Impl.Incidence.GridMultiplicativeDegree
import BktEstimate.Impl.Incidence.ProdSetAlgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Impl.Incidence.GridProductOuterScales

open Specs.MainStatement (prodset)

/-- A dense multiplicative grid has a large vertical subset with the cubic
product-set bound in either of the two outer size ranges. -/
theorem small_prodset_outer_scales :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧
      ∀ {α : Type} [CommGroup α] [DecidableEq α]
        (U V : Finset α) (G : Finset (α × α)) (S : Finset α) (K : ℝ),
        G ⊆ U ×ˢ V → U.Nonempty → V.Nonempty → 1 ≤ K →
        (G.card : ℝ) * K ≥ (U.card : ℝ) * (V.card : ℝ) →
        (G.image fun p => p.1 * p.2) ⊆ S →
        ((S.card : ℝ) ^ 3 ≤ K ^ 4 * ((U.card : ℝ) ^ 2 * (V.card : ℝ)) ∨
          (U.card : ℝ) * (V.card : ℝ) ^ 3 ≤ K ^ 4 * (S.card : ℝ) ^ 3) →
        ∃ V' ⊆ V, V'.Nonempty ∧
          (V'.card : ℝ) ≥ c * K ^ (-C) * (V.card : ℝ) ∧
          ((prodset V' V').card : ℝ) ≤
            C * K ^ C * (S.card : ℝ) ^ 3 / ((U.card : ℝ) * (V.card : ℝ)) := by
  obtain ⟨c₀, D, B, hc₀, hD, hB, hbsg⟩ :=
    Impl.Combinatorics.BalogSzemerediGowers.balog_szemeredi_gowers_mul
  let c : ℝ := min c₀ 1
  let M : ℝ := B ^ 2 / c₀
  let E : ℝ := 3 * D + 4
  let C : ℝ := E + M + 1
  have hc : 0 < c := lt_min hc₀ zero_lt_one
  have hM : 0 < M := by dsimp [M]; positivity
  have hDE : D ≤ E := by dsimp [E]; linarith
  have hfourE : 4 ≤ E := by dsimp [E]; linarith
  have hEC : E ≤ C := by dsimp [C]; linarith
  have hMC : M ≤ C := by dsimp [C]; linarith
  have hC : 0 < C := by linarith
  have hC1 : 1 ≤ C := by linarith
  refine ⟨c, C, hc, hC, ?_⟩
  intro α _ _ U V G S K hG hU hV hK hdensity hGS hscale
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  let u : ℝ := U.card
  let v : ℝ := V.card
  let s : ℝ := S.card
  let X : ℝ := s ^ 3 / (u * v)
  have hu : 0 < u := Nat.cast_pos.mpr hU.card_pos
  have hv : 0 < v := Nat.cast_pos.mpr hV.card_pos
  have huv : 0 < u * v := mul_pos hu hv
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hX : 0 ≤ X := div_nonneg (pow_nonneg hs 3) huv.le
  have hKfour : K ^ (4 : ℝ) = K ^ (4 : ℕ) := by
    simpa using (Real.rpow_natCast K 4)
  rcases hscale with hsmall | hlarge
  · have hGcard : u * v / K ≤ (G.card : ℝ) := (div_le_iff₀ hKpos).mpr hdensity
    obtain ⟨U', _hU'sub, V', hV'sub, hU', hV', hU'card, hV'card, hprod⟩ :=
      hbsg U V G K hG hU hV hK hGcard
    have hsize : c * K ^ (-C) ≤ c₀ * K ^ (-D) := calc
      c * K ^ (-C) ≤ c₀ * K ^ (-C) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hKpos.le _)
      _ ≤ c₀ * K ^ (-D) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hK (by linarith)) hc₀.le
    refine ⟨V', hV'sub, hV', (mul_le_mul_of_nonneg_right hsize hv.le).trans hV'card, ?_⟩
    let q : ℝ := K ^ D
    let a : ℝ := c₀ * q⁻¹ * u
    let x : ℝ := U'.card
    let p : ℝ := B * q * X
    have hq : 0 < q := Real.rpow_pos_of_pos hKpos D
    have ha : 0 < a := mul_pos (mul_pos hc₀ (inv_pos.mpr hq)) hu
    have hx : 0 < x := Nat.cast_pos.mpr hU'.card_pos
    have hax : a ≤ x := by simpa only [a, q, u, x, Real.rpow_neg hKpos.le] using hU'card
    have hlabels : ((G.image fun z => z.1 * z.2).card : ℝ) ≤ s := by
      exact Nat.cast_le.mpr (Finset.card_le_card hGS)
    have hprod_le : ((prodset U' V').card : ℝ) ≤ p := by
      refine hprod.trans ?_
      unfold p q X
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlabels 3)
          (mul_nonneg hB.le hq.le)) huv.le
    have hgrowth : ((prodset U' V').card : ℝ) ≤ (p / x) * x := calc
      _ ≤ p := hprod_le
      _ = (p / x) * x := by field_simp [hx.ne']
    have hpr :=
      Impl.Combinatorics.SumsetFoundations.plunnecke_ruzsa_mul U' V' (p / x) hU' hV' hgrowth 2 0
    rw [Impl.Incidence.ProdSetAlgebra.iterProd_two_prodset, Nat.add_zero] at hpr
    have hXsmall : X / u ≤ K ^ (4 : ℕ) := by
      apply (div_le_iff₀ hu).mpr
      apply (div_le_iff₀ huv).mpr
      calc
        s ^ 3 ≤ K ^ 4 * (u ^ 2 * v) := hsmall
        _ = K ^ 4 * u * (u * v) := by ring
    have hqfour : q ^ 3 * K ^ (4 : ℕ) = K ^ E := by
      have hqcube : q ^ 3 = K ^ (3 * D) := calc
        q ^ 3 = (K ^ D) * (K ^ D) * (K ^ D) := by dsimp [q]; ring
        _ = K ^ (3 * D) := by
          rw [← Real.rpow_add hKpos, ← Real.rpow_add hKpos]
          congr 1
          ring
      rw [hqcube, ← hKfour, ← Real.rpow_add hKpos]
    have hcoeff : M * K ^ E ≤ C * K ^ C := calc
      M * K ^ E ≤ C * K ^ E :=
        mul_le_mul_of_nonneg_right hMC (Real.rpow_nonneg hKpos.le _)
      _ ≤ C * K ^ C :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hK hEC) hC.le
    calc
      ((prodset V' V').card : ℝ) ≤ (p / x) ^ 2 * x := hpr
      _ = p ^ 2 / x := by
        field_simp [hx.ne']
        ring
      _ ≤ p ^ 2 / a := div_le_div_of_nonneg_left (sq_nonneg p) ha hax
      _ = (M * q ^ 3 * X) * (X / u) := by
        dsimp [p, a, M]
        field_simp [hc₀.ne', hq.ne', hu.ne']
        ring
      _ ≤ (M * q ^ 3 * X) * K ^ (4 : ℕ) :=
        mul_le_mul_of_nonneg_left hXsmall (mul_nonneg (mul_nonneg hM.le (pow_nonneg hq.le 3)) hX)
      _ = (M * K ^ E) * X := by rw [← hqfour]; ring
      _ ≤ (C * K ^ C) * X := mul_le_mul_of_nonneg_right hcoeff hX
      _ = C * K ^ C * s ^ 3 / (u * v) := by unfold X; ring
  · have hsize : c * K ^ (-C) ≤ 1 := calc
      c * K ^ (-C) ≤ 1 * K ^ (-C) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hKpos.le _)
      _ = K ^ (-C) := one_mul _
      _ ≤ K ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK (by linarith)
      _ = 1 := Real.rpow_zero _
    refine ⟨V, Finset.Subset.refl V, hV, ?_, ?_⟩
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right hsize hv.le
    have hXlarge : v ^ 2 ≤ K ^ (4 : ℕ) * X := by
      unfold X
      rw [← mul_div_assoc]
      apply (le_div_iff₀ huv).mpr
      calc
        v ^ 2 * (u * v) = u * v ^ 3 := by ring
        _ ≤ K ^ 4 * s ^ 3 := hlarge
    have hcoeff : K ^ (4 : ℕ) ≤ C * K ^ C := calc
      K ^ (4 : ℕ) = K ^ (4 : ℝ) := hKfour.symm
      _ ≤ K ^ C := Real.rpow_le_rpow_of_exponent_le hK (hfourE.trans hEC)
      _ = 1 * K ^ C := (one_mul _).symm
      _ ≤ C * K ^ C := mul_le_mul_of_nonneg_right hC1 (Real.rpow_nonneg hKpos.le _)
    calc
      ((prodset V V).card : ℝ) ≤ v ^ 2 :=
        Impl.Incidence.GridMultiplicativeDegree.prodset_card_le_sq V
      _ ≤ K ^ (4 : ℕ) * X := hXlarge
      _ ≤ (C * K ^ C) * X := mul_le_mul_of_nonneg_right hcoeff hX
      _ = C * K ^ C * s ^ 3 / (u * v) := by unfold X; ring

end Impl.Incidence.GridProductOuterScales
