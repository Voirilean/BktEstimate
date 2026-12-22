import BktEstimate.Specs.WolffGeometry
import BktEstimate.Impl.Applications.Wolff.AffineGeometry.Main
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Impl.Applications.Wolff.SeparatedIntersections

open Specs.MainStatement Specs.WolffGeometry
open Impl.Applications.Wolff.AffineGeometry.Main (line_eq)
open Classical

/-- The scale leaves room to delete the stem or one marked point. -/
private theorem threshold_bounds {F : Type} [Fintype F] {n D : ℝ} (h : Scale F n D) :
    2 ≤ n / D ^ 3 ∧ 2 ≤ n ^ 2 / D ^ 3 := by
  have hD : 2 ≤ D := by linarith only [h.loss]
  have hD0 : 0 < D := by linarith only [hD]
  have hD1 : 1 ≤ D := by linarith only [hD]
  have hn1 : 1 ≤ n := (one_le_pow₀ hD1).trans h.room
  have hsmall : 2 * D ^ 3 ≤ n := by
    calc
      _ ≤ D * D ^ 3 := mul_le_mul_of_nonneg_right hD (by positivity)
      _ = D ^ 4 := by ring
      _ ≤ D ^ 80 := pow_le_pow_right₀ hD1 (by decide)
      _ ≤ n := h.room
  exact ⟨(le_div_iff₀ (by positivity)).2 hsmall,
    (le_div_iff₀ (by positivity)).2 (hsmall.trans (by nlinarith only [hn1]))⟩

theorem many_separated_pairs :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (n D : ℝ) (M : Family F),
      Scale F n D → Core M n D →
      ∀ s ∈ M, n ^ 6 / (8 * D ^ 12) ≤
        (((M ×ˢ M).filter fun ab => ab.1 ≠ ab.2 ∧
          ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x ∈ ab.1 ∧ y ∈ ab.2).card : ℝ) := by
  intro F instF instFin instDec n D M scale core s hs
  let R := s.filter fun x => n / D ^ 3 ≤ ((M.filter fun a => x ∈ a).card : ℝ)
  let A := fun x : Point F => (M.filter fun a => x ∈ a).erase s
  let block := fun z : Point F × Point F => A z.1 ×ˢ A z.2
  have in_s {x : Point F} (hx : x ∈ R) : x ∈ s := (Finset.mem_filter.mp hx).1
  have in_A {x : Point F} {a : Line F} (ha : a ∈ A x) :
      a ≠ s ∧ a ∈ M ∧ x ∈ a := by
    obtain ⟨hne, h⟩ := Finset.mem_erase.mp ha
    exact ⟨hne, Finset.mem_filter.mp h⟩
  -- A line other than the stem determines its intersection point uniquely.
  have unique {x y : Point F} {a : Line F} (hx : x ∈ R) (hy : y ∈ R)
      (ha : a ∈ A x) (hb : a ∈ A y) : x = y := by
    by_contra hxy
    obtain ⟨hne, hm, hxa⟩ := in_A ha
    exact hne (line_eq a s x y (core.lines a hm) (core.lines s hs)
      hxy hxa (in_A hb).2.2 (in_s hx) (in_s hy))
  have hsub : R.offDiag.biUnion block ⊆ ((M ×ˢ M).filter fun ab => ab.1 ≠ ab.2 ∧
      ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x ∈ ab.1 ∧ y ∈ ab.2) := by
    intro ab hab
    obtain ⟨z, hz, habz⟩ := Finset.mem_biUnion.mp hab
    obtain ⟨hx, hy, hxy⟩ := Finset.mem_offDiag.mp hz
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp habz
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(in_A ha).2.1, (in_A hb).2.1⟩,
      ?_, z.1, in_s hx, z.2, in_s hy, hxy, (in_A ha).2.2, (in_A hb).2.2⟩
    intro he
    exact hxy (unique hx hy ha (he.symm ▸ hb : ab.1 ∈ A z.2))
  have hcard : (R.offDiag.biUnion block).card = ∑ z ∈ R.offDiag, (block z).card := by
    apply Finset.card_biUnion
    intro z hz w hw hzw
    obtain ⟨hx, hy, _⟩ := Finset.mem_offDiag.mp hz
    obtain ⟨hx', hy', _⟩ := Finset.mem_offDiag.mp hw
    apply Finset.disjoint_left.mpr
    intro ab hzab hwab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hzab
    obtain ⟨ha', hb'⟩ := Finset.mem_product.mp hwab
    exact hzw (Prod.ext (unique hx hx' ha ha') (unique hy hy' hb hb'))
  have hD : 0 < D := by linarith only [scale.loss]
  have hn : 0 < n := lt_of_lt_of_le (by positivity) scale.room
  obtain ⟨hd, hr⟩ := threshold_bounds scale
  have hA {x : Point F} (hx : x ∈ R) : n / D ^ 3 / 2 ≤ ((A x).card : ℝ) := by
    have hmem : s ∈ M.filter (fun a => x ∈ a) := Finset.mem_filter.mpr ⟨hs, in_s hx⟩
    have he : ((A x).card : ℝ) + 1 = ((M.filter fun a => x ∈ a).card : ℝ) := by
      exact_mod_cast Finset.card_erase_add_one hmem
    linarith only [hd, he, (Finset.mem_filter.mp hx).2]
  have hR : n ^ 2 / D ^ 3 ≤ (R.card : ℝ) := core.rich s hs
  have hR1 : 1 ≤ R.card := by
    exact_mod_cast (show (1 : ℝ) ≤ R.card by linarith only [hr, hR])
  have hOD : (n ^ 2 / D ^ 3) * (n ^ 2 / D ^ 3 / 2) ≤ (R.offDiag.card : ℝ) := by
    have hsq : R.card ≤ R.card * R.card := by
      simpa using Nat.mul_le_mul_left R.card hR1
    rw [Finset.offDiag_card, Nat.cast_sub hsq, Nat.cast_mul]
    calc
      _ ≤ (R.card : ℝ) * (R.card - 1 : ℝ) :=
        mul_le_mul hR (by linarith only [hR, hr]) (by positivity) (by positivity)
      _ = _ := by ring
  apply le_trans _ (Nat.cast_le.mpr (Finset.card_le_card hsub))
  rw [hcard, Nat.cast_sum]
  calc
    _ = (n ^ 2 / D ^ 3) * (n ^ 2 / D ^ 3 / 2) * (n / D ^ 3 / 2) ^ 2 := by
      field_simp
      ring
    _ ≤ (R.offDiag.card : ℝ) * (n / D ^ 3 / 2) ^ 2 :=
      mul_le_mul_of_nonneg_right hOD (sq_nonneg _)
    _ = ∑ _z ∈ R.offDiag, (n / D ^ 3 / 2) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro z hz
      obtain ⟨hx, hy, _⟩ := Finset.mem_offDiag.mp hz
      dsimp only [block]
      rw [Finset.card_product, Nat.cast_mul, sq]
      exact mul_le_mul (hA hx) (hA hy) (by linarith only [hd]) (Nat.cast_nonneg _)

end Impl.Applications.Wolff.SeparatedIntersections
