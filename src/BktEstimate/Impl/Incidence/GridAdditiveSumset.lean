import BktEstimate.Specs.MainStatement
import BktEstimate.Specs.CombinatoricsHelpers
import BktEstimate.Impl.Combinatorics.SumsetFoundations
import BktEstimate.Impl.Combinatorics.BalogSzemerediGowers
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small sumset from a popular slope

If many pairs `(x₀, x₁) ∈ A × A'` satisfy `(1 - t₀) * x₀ + t₀ * x₁ ∈ A`,
transport the graph by `(x₀, x₁) ↦ ((1 - t₀) * x₀, t₀ * x₁)` and apply the
additive Balog–Szemerédi–Gowers theorem. Plünnecke–Ruzsa with `(m, n) = (2, 0)`
upgrades the resulting sumset into a doubling bound, and multiplication by
`t₀⁻¹` returns a large subset of `A'`.
-/

namespace Impl.Incidence.GridAdditiveSumset

open Finset
open Specs.MainStatement
open Specs.CombinatoricsHelpers

lemma mem_sumset {α : Type} [Add α] [DecidableEq α] {A B : Finset α} {z : α} :
    z ∈ sumset A B ↔ ∃ a ∈ A, ∃ b ∈ B, z = a + b := by
  constructor
  · intro hz
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    exact ⟨p.1, ha, p.2, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, rfl⟩

lemma sumset_zero_left {α : Type} [AddCommGroup α] [DecidableEq α] (A : Finset α) :
    sumset {(0 : α)} A = A := by
  ext x
  constructor
  · intro hx
    rw [mem_sumset] at hx
    rcases hx with ⟨a, ha, b, hb, rfl⟩
    have ha0 : a = 0 := mem_singleton.mp ha
    subst ha0
    simpa using hb
  · intro hx
    rw [mem_sumset]
    exact ⟨0, mem_singleton.mpr rfl, x, hx, by simp⟩

lemma sumset_zero_right {α : Type} [AddCommGroup α] [DecidableEq α] (A : Finset α) :
    sumset A {(0 : α)} = A := by
  ext x
  constructor
  · intro hx
    rw [mem_sumset] at hx
    rcases hx with ⟨a, ha, b, hb, rfl⟩
    have hb0 : b = 0 := mem_singleton.mp hb
    subst hb0
    simpa using ha
  · intro hx
    rw [mem_sumset]
    exact ⟨x, hx, 0, mem_singleton.mpr rfl, by simp⟩

/-- `iterSum B 2 + (- iterSum B 0)` is the ordinary sumset `B + B`. -/
lemma iterSum_two_sumset {α : Type} [AddCommGroup α] [DecidableEq α] (B : Finset α) :
    sumset (iterSum B 2) ((iterSum B 0).image fun x => -x) = sumset B B := by
  have h0 : iterSum B 0 = {(0 : α)} := rfl
  have h1raw : iterSum B 1 = sumset (iterSum B 0) B := rfl
  have h1 : iterSum B 1 = B := by
    rw [h1raw, h0, sumset_zero_left]
  have h2raw : iterSum B 2 = sumset (iterSum B 1) B := rfl
  have h2 : iterSum B 2 = sumset B B := by
    rw [h2raw, h1]
  have hneg : ({(0 : α)} : Finset α).image (fun x => -x) = {0} := by
    ext x
    simp
  rw [h2, h0, hneg, sumset_zero_right]

lemma sumset_image_mul {F : Type} [CommSemiring F] [DecidableEq F] (c : F)
    (A B : Finset F) :
    sumset (A.image fun x => c * x) (B.image fun x => c * x) =
      (sumset A B).image fun x => c * x := by
  ext z
  constructor
  · intro hz
    rw [mem_sumset] at hz
    rcases hz with ⟨u, hu, v, hv, rfl⟩
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
    refine mem_image.mpr ⟨a + b, ?_, ?_⟩
    · rw [mem_sumset]
      exact ⟨a, ha, b, hb, rfl⟩
    · rw [mul_add]
  · intro hz
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hz
    rw [mem_sumset] at hs
    rcases hs with ⟨a, ha, b, hb, rfl⟩
    rw [mem_sumset]
    refine ⟨c * a, mem_image.mpr ⟨a, ha, rfl⟩, c * b, mem_image.mpr ⟨b, hb, rfl⟩, ?_⟩
    rw [mul_add]

lemma mul_left_inj {F : Type} [Field F] {c : F} (hc : c ≠ 0) :
    Function.Injective (fun x : F => c * x) :=
  fun _ _ h => mul_left_cancel₀ hc h

lemma card_sumset_mul {F : Type} [Field F] [DecidableEq F] {c : F}
    (hc : c ≠ 0) (A B : Finset F) :
    (sumset (A.image fun x => c * x) (B.image fun x => c * x)).card =
      (sumset A B).card := by
  rw [sumset_image_mul]
  exact card_image_of_injective _ (mul_left_inj hc)

lemma card_mul_image {F : Type} [Field F] [DecidableEq F] {c : F}
    (hc : c ≠ 0) (A : Finset F) :
    (A.image fun x => c * x).card = A.card :=
  card_image_of_injective _ (mul_left_inj hc)

private lemma div_sq_le {S sUpper nX nLower : ℝ}
    (hS0 : 0 ≤ S) (hS : S ≤ sUpper) (hnL : 0 < nLower) (hn : nLower ≤ nX) :
    S ^ 2 / nX ≤ sUpper ^ 2 / nLower := by
  have hnX : 0 < nX := lt_of_lt_of_le hnL hn
  have hsq : S ^ 2 ≤ sUpper ^ 2 := pow_le_pow_left₀ hS0 hS 2
  have hinv : nX⁻¹ ≤ nLower⁻¹ := inv_anti₀ hnL hn
  calc
    S ^ 2 / nX = S ^ 2 * nX⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ sUpper ^ 2 * nX⁻¹ :=
        mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr hnX.le)
    _ ≤ sUpper ^ 2 * nLower⁻¹ :=
        mul_le_mul_of_nonneg_left hinv (pow_nonneg (le_trans hS0 hS) 2)
    _ = sUpper ^ 2 / nLower := by rw [div_eq_mul_inv]

private lemma mul_cube_le {coeff sumCard aA aA' : ℝ}
    (hcoeff : 0 ≤ coeff) (hsum0 : 0 ≤ sumCard) (hsum : sumCard ≤ aA)
    (haA : 0 < aA) (haA' : 0 < aA') :
    coeff * sumCard ^ 3 / (aA * aA') ≤ coeff * aA ^ 2 / aA' := by
  have hpow : sumCard ^ 3 ≤ aA ^ 3 := pow_le_pow_left₀ hsum0 hsum 3
  have hden : 0 ≤ aA * aA' := mul_nonneg haA.le haA'.le
  have h1 : coeff * sumCard ^ 3 / (aA * aA') ≤ coeff * aA ^ 3 / (aA * aA') := by
    refine div_le_div_of_nonneg_right ?_ hden
    exact mul_le_mul_of_nonneg_left hpow hcoeff
  have h2 : coeff * aA ^ 3 / (aA * aA') = coeff * aA ^ 2 / aA' := by
    field_simp
    ring
  exact le_trans h1 (le_of_eq h2)

private lemma rpow_const_le {M E C K : ℝ} (hM : 0 ≤ M) (hE : E ≤ C) (hMC : M ≤ C)
    (hK : 1 ≤ K) : M * K ^ E ≤ C * K ^ C := by
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hpow : K ^ E ≤ K ^ C := Real.rpow_le_rpow_of_exponent_le hK hE
  have h1 : M * K ^ E ≤ C * K ^ E :=
    mul_le_mul_of_nonneg_right hMC (Real.rpow_nonneg hKpos.le E)
  have h2 : C * K ^ E ≤ C * K ^ C :=
    mul_le_mul_of_nonneg_left hpow (le_trans hM hMC)
  exact le_trans h1 h2

/-- Algebraic form of the BSG/Plünnecke constant after cancelling `|A|`. -/
private lemma scale_bound_identity (c0 C0 C0' K aA aA' : ℝ)
    (hc0 : 0 < c0) (hK : 0 < K) (haA : 0 < aA) (haA' : 0 < aA') :
    (C0' * K ^ C0 * aA ^ 2 / aA') ^ 2 / (c0 * K ^ (-C0) * aA) =
      C0' ^ 2 / c0 * K ^ (3 * C0) * aA ^ 3 / aA' ^ 2 := by
  set p : ℝ := K ^ C0 with hpdef
  have hp : 0 < p := by
    rw [hpdef]
    exact Real.rpow_pos_of_pos hK C0
  have hneg : K ^ (-C0) = p⁻¹ := by
    rw [hpdef]
    exact Real.rpow_neg hK.le C0
  have hp3 : p ^ 3 = K ^ (3 * C0) := by
    have hcube : p ^ 3 = p * p * p := by ring
    rw [hcube, hpdef]
    calc
      K ^ C0 * K ^ C0 * K ^ C0
          = K ^ (C0 + C0) * K ^ C0 := by rw [← Real.rpow_add hK C0 C0]
      _ = K ^ (C0 + C0 + C0) := by rw [← Real.rpow_add hK (C0 + C0) C0]
      _ = K ^ (3 * C0) := by congr 1; ring
  have halg :
      (C0' * p * aA ^ 2 / aA') ^ 2 / (c0 * p⁻¹ * aA) =
        C0' ^ 2 / c0 * p ^ 3 * aA ^ 3 / aA' ^ 2 := by
    field_simp
    ring
  rw [hneg, halg, hp3]

theorem small_sumset_from_slope :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧
      ∀ {q : ℕ} [Fact q.Prime] (A A' : Finset (ZMod q)) (t0 : ZMod q) (K : ℝ),
        A' ⊆ A → t0 ≠ 0 → t0 ≠ 1 → A.Nonempty → A'.Nonempty → 1 ≤ K →
        (((A ×ˢ A').filter fun p => (1 - t0) * p.1 + t0 * p.2 ∈ A).card : ℝ) * K ≥
          (A.card : ℝ) * (A'.card : ℝ) →
        ∃ A_add ⊆ A', A_add.Nonempty ∧
          (A_add.card : ℝ) ≥ c * K ^ (-C) * (A'.card : ℝ) ∧
          ((sumset A_add A_add).card : ℝ) ≤
            C * K ^ C * (A.card : ℝ) ^ 3 / (A'.card : ℝ) ^ 2 := by
  rcases Impl.Combinatorics.BalogSzemerediGowers.balog_szemeredi_gowers_add with
    ⟨c0, C0, C0', hc0, hC0, hC0', hBSG⟩
  let M : ℝ := C0' ^ 2 / c0
  let E : ℝ := 3 * C0
  let C : ℝ := max (max E M) (max C0 (1 : ℝ))
  have hMpos : 0 < M := div_pos (sq_pos_of_pos hC0') hc0
  have hEle : E ≤ C := le_trans (le_max_left E M) (le_max_left (max E M) (max C0 1))
  have hMle : M ≤ C := le_trans (le_max_right E M) (le_max_left (max E M) (max C0 1))
  have hC0le : C0 ≤ C := le_trans (le_max_left C0 (1 : ℝ)) (le_max_right (max E M) (max C0 1))
  have h1le : (1 : ℝ) ≤ C := le_trans (le_max_right C0 (1 : ℝ)) (le_max_right (max E M) (max C0 1))
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one h1le
  refine ⟨c0, C, hc0, hCpos, ?_⟩
  intro q _ A A' t0 K _hAsub ht0 ht1 hA hA' hK hpop
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hs : 1 - t0 ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
  let G : Finset (ZMod q × ZMod q) :=
    (A ×ˢ A').filter fun p => (1 - t0) * p.1 + t0 * p.2 ∈ A
  let φ : ZMod q × ZMod q → ZMod q × ZMod q :=
    fun p => ((1 - t0) * p.1, t0 * p.2)
  let X : Finset (ZMod q) := A.image fun x => (1 - t0) * x
  let Y : Finset (ZMod q) := A'.image fun y => t0 * y
  let G' : Finset (ZMod q × ZMod q) := G.image φ
  have hinjφ : Function.Injective φ := by
    intro p₁ p₂ h
    rw [Prod.ext_iff] at h
    exact Prod.ext (mul_left_cancel₀ hs h.1) (mul_left_cancel₀ ht0 h.2)
  have hXcard : X.card = A.card := card_mul_image hs A
  have hYcard : Y.card = A'.card := card_mul_image ht0 A'
  have hG'card : G'.card = G.card := card_image_of_injective _ hinjφ
  have hXne : X.Nonempty := hA.image _
  have hYne : Y.Nonempty := hA'.image _
  have hG'sub : G' ⊆ X ×ˢ Y := by
    intro qxy hqxy
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hqxy
    have hpAB : p ∈ A ×ˢ A' := (mem_filter.mp hp).1
    obtain ⟨ha, ha'⟩ := mem_product.mp hpAB
    exact mem_product.mpr ⟨mem_image_of_mem _ ha, mem_image_of_mem _ ha'⟩
  have hSumSub : (G'.image fun p => p.1 + p.2) ⊆ A := by
    intro z hz
    obtain ⟨qxy, hqxy, rfl⟩ := mem_image.mp hz
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hqxy
    exact (mem_filter.mp hp).2
  set aA : ℝ := (A.card : ℝ)
  set aA' : ℝ := (A'.card : ℝ)
  have haA : 0 < aA := by
    dsimp [aA]
    exact_mod_cast hA.card_pos
  have haA' : 0 < aA' := by
    dsimp [aA']
    exact_mod_cast hA'.card_pos
  have hGge : (X.card : ℝ) * (Y.card : ℝ) / K ≤ (G'.card : ℝ) := by
    rw [hG'card, hXcard, hYcard]
    have hdiv : aA * aA' / K ≤ (G.card : ℝ) := by
      rw [div_le_iff₀ hKpos]
      simpa [aA, aA', G] using hpop
    simpa [aA, aA'] using hdiv
  rcases hBSG X Y G' K hG'sub hXne hYne hK hGge with
    ⟨X', hX'sub, Y', hY'sub, hX'ne, hY'ne, hX'card, hY'card, hsum⟩
  set S : ℝ := ((sumset X' Y').card : ℝ)
  set nX : ℝ := (X'.card : ℝ)
  set sumCard : ℝ := ((G'.image fun p => p.1 + p.2).card : ℝ)
  have hsumCard_le : sumCard ≤ aA := by
    dsimp [sumCard, aA]
    exact_mod_cast card_le_card hSumSub
  have hsum0 : 0 ≤ sumCard := by
    dsimp [sumCard]
    exact Nat.cast_nonneg _
  have hcoeff : 0 ≤ C0' * K ^ C0 :=
    mul_nonneg hC0'.le (Real.rpow_nonneg hKpos.le C0)
  have hS_le : S ≤ C0' * K ^ C0 * aA ^ 2 / aA' := by
    have hBSG' : S ≤ C0' * K ^ C0 * sumCard ^ 3 / ((X.card : ℝ) * (Y.card : ℝ)) := by
      simpa [S, sumCard] using hsum
    have hden : (X.card : ℝ) * (Y.card : ℝ) = aA * aA' := by
      rw [hXcard, hYcard]
    rw [hden] at hBSG'
    exact le_trans hBSG' (mul_cube_le hcoeff hsum0 hsumCard_le haA haA')
  have hnXpos : 0 < nX := by
    dsimp [nX]
    exact_mod_cast hX'ne.card_pos
  have hnLower : c0 * K ^ (-C0) * aA ≤ nX := by
    have hcast : (X.card : ℝ) = aA := congrArg Nat.cast hXcard
    simpa [hcast] using hX'card
  have hnLpos : 0 < c0 * K ^ (-C0) * aA :=
    mul_pos (mul_pos hc0 (Real.rpow_pos_of_pos hKpos (-C0))) haA
  have hS0 : 0 ≤ S := by
    dsimp [S]
    exact Nat.cast_nonneg _
  have hcancel : (S / nX) * nX = S := by
    field_simp [ne_of_gt hnXpos]
  have hPR :=
    Impl.Combinatorics.SumsetFoundations.plunnecke_ruzsa_add X' Y' (S / nX) hX'ne hY'ne
      (by
        have : S ≤ (S / nX) * nX := le_of_eq hcancel.symm
        simpa [S, nX] using this)
      2 0
  have hYY : ((sumset Y' Y').card : ℝ) ≤ S ^ 2 / nX := by
    have hIter := iterSum_two_sumset Y'
    rw [hIter] at hPR
    have hpow : (S / nX) ^ (2 + 0) * nX = S ^ 2 / nX := by
      have htwo : (2 : ℕ) + 0 = 2 := rfl
      rw [htwo]
      field_simp [ne_of_gt hnXpos]
      ring
    exact le_trans (by simpa [nX] using hPR) (le_of_eq hpow)
  have hsq : S ^ 2 / nX ≤ (C0' * K ^ C0 * aA ^ 2 / aA') ^ 2 / (c0 * K ^ (-C0) * aA) :=
    div_sq_le hS0 hS_le hnLpos hnLower
  have hident :
      (C0' * K ^ C0 * aA ^ 2 / aA') ^ 2 / (c0 * K ^ (-C0) * aA) =
        M * K ^ E * aA ^ 3 / aA' ^ 2 := by
    simpa [M, E] using
      (scale_bound_identity c0 C0 C0' K aA aA' hc0 hKpos haA haA')
  have hfrac : 0 ≤ aA ^ 3 / aA' ^ 2 :=
    div_nonneg (pow_nonneg haA.le 3) (pow_nonneg haA'.le 2)
  have hMK : M * K ^ E ≤ C * K ^ C :=
    rpow_const_le hMpos.le hEle hMle hK
  have hYYfinal : ((sumset Y' Y').card : ℝ) ≤ C * K ^ C * (aA ^ 3 / aA' ^ 2) := by
    have hstep : ((sumset Y' Y').card : ℝ) ≤ M * K ^ E * (aA ^ 3 / aA' ^ 2) := by
      have h1 : ((sumset Y' Y').card : ℝ) ≤ M * K ^ E * aA ^ 3 / aA' ^ 2 :=
        le_trans hYY (le_trans hsq (le_of_eq hident))
      simpa [mul_div_assoc] using h1
    exact le_trans hstep (mul_le_mul_of_nonneg_right hMK hfrac)
  let A_add : Finset (ZMod q) := Y'.image fun y => t0⁻¹ * y
  have hAadd_ne : A_add.Nonempty := hY'ne.image _
  have hAadd_sub : A_add ⊆ A' := by
    intro a ha
    obtain ⟨y, hy, rfl⟩ := mem_image.mp ha
    have hyY : y ∈ Y := hY'sub hy
    obtain ⟨a0, ha0, rfl⟩ := mem_image.mp hyY
    have hback : t0⁻¹ * (t0 * a0) = a0 := by
      rw [← mul_assoc, inv_mul_cancel₀ ht0, one_mul]
    rw [hback]
    exact ha0
  have hYeq : Y' = A_add.image fun a => t0 * a := by
    ext y
    constructor
    · intro hy
      refine mem_image.mpr ⟨t0⁻¹ * y, ?_, ?_⟩
      · exact mem_image.mpr ⟨y, hy, rfl⟩
      · rw [← mul_assoc, mul_inv_cancel₀ ht0, one_mul]
    · intro hy
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
      obtain ⟨y0, hy0, rfl⟩ := mem_image.mp ha
      rw [← mul_assoc, mul_inv_cancel₀ ht0, one_mul]
      exact hy0
  have hsumEq : (sumset A_add A_add).card = (sumset Y' Y').card := by
    rw [hYeq]
    exact (card_sumset_mul ht0 A_add A_add).symm
  have hcardA : (A_add.card : ℝ) = (Y'.card : ℝ) := by
    have hnat : A_add.card = Y'.card :=
      card_image_of_injective _ (mul_left_inj (inv_ne_zero ht0))
    exact congrArg Nat.cast hnat
  have hlower : (A_add.card : ℝ) ≥ c0 * K ^ (-C) * aA' := by
    have hYlow : c0 * K ^ (-C0) * aA' ≤ (Y'.card : ℝ) := by
      have hcast : (Y.card : ℝ) = aA' := congrArg Nat.cast hYcard
      simpa [hcast] using hY'card
    have hexp : K ^ (-C) ≤ K ^ (-C0) :=
      Real.rpow_le_rpow_of_exponent_le hK (neg_le_neg hC0le)
    have hcoeff_le : c0 * K ^ (-C) ≤ c0 * K ^ (-C0) :=
      mul_le_mul_of_nonneg_left hexp hc0.le
    have hprod : c0 * K ^ (-C) * aA' ≤ c0 * K ^ (-C0) * aA' :=
      mul_le_mul_of_nonneg_right hcoeff_le haA'.le
    rw [hcardA]
    exact le_trans hprod hYlow
  have hupper : ((sumset A_add A_add).card : ℝ) ≤ C * K ^ C * (aA ^ 3 / aA' ^ 2) := by
    rw [hsumEq]
    exact hYYfinal
  refine ⟨A_add, hAadd_sub, hAadd_ne, hlower, ?_⟩
  · calc
      ((sumset A_add A_add).card : ℝ) ≤ C * K ^ C * (aA ^ 3 / aA' ^ 2) := hupper
      _ = C * K ^ C * aA ^ 3 / aA' ^ 2 := by rw [← mul_div_assoc]
