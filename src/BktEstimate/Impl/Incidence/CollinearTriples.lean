import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic
import BktEstimate.Specs.MainStatement
import BktEstimate.Impl.Combinatorics.SumsetFoundations
import BktEstimate.Impl.Incidence.ProjectiveGrid
import BktEstimate.Impl.Incidence.PopularityTwoBushes
import BktEstimate.Impl.CollinearTriples.PopularLines
import BktEstimate.Impl.CollinearTriples.TripleCount

/-!
# Collinear Triple Extraction from High Incidence Configurations

This module proves `Impl.Incidence.CollinearTriples.collinear_triples_from_high_incidences`
(card `C06D`, Bourgain--Katz--Tao Section 6, equations (11)--(15)):

1. Apply `Impl.Incidence.PopularityTwoBushes.two_bushes_from_high_incidences` and
   `Impl.Incidence.ProjectiveGrid.proj_grid_from_two_bushes` to obtain a normalized grid
   `A × B`, a grid slice `Pimg ⊆ A × B`, and a non-horizontal line family `L0`
   satisfying `|A|, |B| ≤ (2/c_L) N^{1/2 + ε}`, `|Pimg|, |L0| ≤ N`, and
   `projIncidences Pimg L0 ≥ c_i N^{3/2 - K_g ε}`.
2. Apply `Impl.CollinearTriples.PopularLines.popular_lines` (card `C06D2`) at a
   rescaled exponent `ε_pop = α * ε` to extract popular lines `L1 ⊆ L0` and
   two distinct grid heights `b0 ≠ b1 ∈ B`.
3. Apply `Impl.CollinearTriples.TripleCount.triple_count` (card `C06D3`) at
   `ε_tc = β * ε` to rescale `(b0, b1) ↦ (0, 1)`, obtaining `B' ⊆ F` with
   `|B'| = |B|` and at least `c₁ N^{3/2 - K_exp ε}` collinear triples
   `(t, x0, x1) ∈ B' × A × A` with `t ≠ 0, 1` and `(1 - t) * x0 + t * x1 ∈ A`.
-/

set_option maxHeartbeats 2000000

namespace Impl.Incidence.CollinearTriples

open Classical
open Specs.MainStatement
open Impl.Incidence.ProjectiveGrid (affinePt projPt100)
open scoped BigOperators

noncomputable section

/-- Grid normalization and non-horizontal incidence extraction retaining the
grid side bounds `|A|, |B| ≤ C_AB N^{1/2 + ε}` from the line-degree lower bound
of `Impl.Incidence.PopularityTwoBushes.two_bushes_from_high_incidences`. -/
private lemma grid_and_incidence_extraction :
    ∃ (C₀ K c_g c_i C_AB : ℝ),
      0 < C₀ ∧ 0 < K ∧ 0 < c_g ∧ 0 < c_i ∧ 0 < C_AB ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ (1 : ℝ) / 24 → ε ≤ (1 : ℝ) / (2 * K) →
        ∃ (N₀ : ℝ), 1 < N₀ ∧
          ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F]
            (N : ℝ) (P : Finset (ProjPoint F)) (L : Finset (ProjLine F)),
            N₀ ≤ N →
            (P.card : ℝ) ≤ N →
            (L.card : ℝ) ≤ N →
            C₀ * N ^ ((3 : ℝ) / 2 - ε) ≤ (projIncidences P L : ℝ) →
            ∃ (Pimg : Finset (ProjPoint F)) (L0 : Finset (ProjLine F))
              (A B : Finset F),
              (∀ p ∈ Pimg, ∃ a ∈ A, ∃ b ∈ B, p = affinePt a b) ∧
              (∀ l ∈ L0, ¬ projIncident (projPt100 F) l) ∧
              (Pimg.card : ℝ) ≤ N ∧
              (L0.card : ℝ) ≤ N ∧
              (A.card : ℝ) ≤ C_AB * N ^ ((1 : ℝ) / 2 + ε) ∧
              (B.card : ℝ) ≤ C_AB * N ^ ((1 : ℝ) / 2 + ε) ∧
              (Pimg.card : ℝ) ≥ c_g * N ^ (1 - K * ε) ∧
              (projIncidences Pimg L0 : ℝ) ≥ c_i * N ^ ((3 : ℝ) / 2 - K * ε) := by
  classical
  obtain ⟨C₀, K₁, c₁, c_L, c_P, hC₀, hK₁, hc₁, hcL, hcP, htwo⟩ :=
    Impl.Incidence.PopularityTwoBushes.two_bushes_from_high_incidences
  let K : ℝ := K₁ + 4
  have hKpos : 0 < K := by dsimp [K]; linarith only [hK₁]
  have hKne : K ≠ 0 := ne_of_gt hKpos
  let c_g : ℝ := c₁ / 2
  have hcgpos : 0 < c_g := by dsimp [c_g]; positivity
  let c_i : ℝ := c₁ * c_P / 4
  have hcipos : 0 < c_i := by dsimp [c_i]; positivity
  let C_AB : ℝ := 2 / c_L
  have hCABpos : 0 < C_AB := by dsimp [C_AB]; positivity
  refine ⟨C₀, K, c_g, c_i, C_AB, hC₀, hKpos, hcgpos, hcipos, hCABpos, ?_⟩
  intro ε hεpos hεle24 hεleK
  obtain ⟨Nbase, hNbase, htwoN⟩ := htwo ε hεpos hεle24
  have hεleK_inv : ε ≤ (2 * K)⁻¹ := by simpa [one_div] using hεleK
  have hK1p2 : K₁ + 2 = K - 2 := by dsimp [K]; ring
  have hKm2nonneg : 0 ≤ K - 2 := by dsimp [K]; linarith only [hK₁]
  have hgap : (K₁ + 2) * ε - (1 : ℝ) / 2 ≤ -(1 / K) := by
    have hle : (K - 2) * ε ≤ (K - 2) / (2 * K) :=
      mul_le_mul_of_nonneg_left hεleK_inv hKm2nonneg
    rw [hK1p2]
    have hfrac : (K - 2) / (2 * K) - (1 : ℝ) / 2 = -(1 / K) := by
      field_simp [hKne]
      ring
    linarith only [hle, hfrac]
  let e : ℝ := (1 : ℝ) / K
  have hepos : 0 < e := by dsimp [e]; positivity
  let a : ℝ := (1 : ℝ) / 2 - ε
  have hapos : 0 < a := by dsimp [a]; linarith only [hεle24]
  have hane : a ≠ 0 := ne_of_gt hapos
  let T₁ : ℝ := max 2 (2 / c₁)
  have hT₁ge2 : 2 ≤ T₁ := le_max_left _ _
  have hT₁ge : 2 / c₁ ≤ T₁ := le_max_right _ _
  have hT₁pos : 0 < T₁ := lt_of_lt_of_le (by norm_num) hT₁ge2
  let T₂ : ℝ := max 2 (2 / c_P)
  have hT₂ge2 : 2 ≤ T₂ := le_max_left _ _
  have hT₂ge : 2 / c_P ≤ T₂ := le_max_right _ _
  have hT₂pos : 0 < T₂ := lt_of_lt_of_le (by norm_num) hT₂ge2
  let N₀ : ℝ := max Nbase (max (T₁ ^ K) (T₂ ^ (1 / a)))
  have hN₀gt1 : 1 < N₀ := lt_of_lt_of_le hNbase (le_max_left _ _)
  refine ⟨N₀, hN₀gt1, ?_⟩
  intro F _ _ _ N P L hN hP hL hI
  have hNgt1 : 1 < N := lt_of_lt_of_le hN₀gt1 hN
  have hNpos : 0 < N := by linarith only [hNgt1]
  have hNge1 : (1 : ℝ) ≤ N := le_of_lt hNgt1
  have hNbase_le : Nbase ≤ N := le_trans (le_max_left _ _) hN
  obtain ⟨P', L', p₀, p₁, m_L, M_L, hP'sub, _hL'sub, _hp₀, _hp₁, hp₀p₁, hm2,
      hmLower, hMLupper, hlineLower, hlineUpper, hpointDeg, hGlower0⟩ :=
    htwoN N P L hNbase_le hP hL hI
  let hG_def : Finset (ProjPoint F) :=
    P'.filter fun p =>
      (p ≠ p₀ ∧ ∃ l ∈ L', projIncident p l ∧ projIncident p₀ l) ∧
      (p ≠ p₁ ∧ ∃ l ∈ L', projIncident p l ∧ projIncident p₁ l)
  have hGlower0' : c₁ * N ^ ((1 : ℝ) - K₁ * ε) ≤ (hG_def.card : ℝ) := by
    simpa [hG_def] using hGlower0
  obtain ⟨φ, ψ, A, B, hinc, _hφp0, _hφp1, hA, hB, hGupper0⟩ :=
    Impl.Incidence.ProjectiveGrid.proj_grid_from_two_bushes
      P' L' p₀ p₁ m_L M_L hp₀p₁ hlineLower hlineUpper
  let P0 : Finset (ProjPoint F) := P'.filter fun p =>
    ∃ a ∈ A, ∃ b ∈ B, φ p = affinePt a b
  have hP0sub : P0 ⊆ P' := fun _ hp => (Finset.mem_filter.mp hp).1
  have hP0grid : ∀ p ∈ P0, ∃ a ∈ A, ∃ b ∈ B,
      φ p = affinePt a b :=
    fun _ hp => (Finset.mem_filter.mp hp).2
  have hGupper : hG_def.card ≤ M_L + P0.card := by
    simpa [hG_def, P0] using hGupper0
  -- Upper bounds on |A| and |B| from (m_L - 1) * |A|, (m_L - 1) * |B| ≤ |P'| ≤ N
  have hP'leN : (P'.card : ℝ) ≤ N := by
    have hsub : (P'.card : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast Finset.card_le_card hP'sub
    exact le_trans hsub hP
  have hm_half_le : (c_L / 2) * N ^ ((1 : ℝ) / 2 - ε) ≤ ((m_L - 1 : ℕ) : ℝ) := by
    have hm2R : (2 : ℝ) ≤ (m_L : ℝ) := by exact_mod_cast hm2
    have hsub1 : (m_L : ℝ) / 2 ≤ ((m_L - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ m_L)]
      norm_num
      linarith only [hm2R]
    have hhalf : (c_L / 2) * N ^ ((1 : ℝ) / 2 - ε) ≤ (m_L : ℝ) / 2 := by
      linarith only [hmLower]
    exact le_trans hhalf hsub1
  have hcoeff_pos : 0 < (c_L / 2) * N ^ ((1 : ℝ) / 2 - ε) := by
    have := Real.rpow_pos_of_pos hNpos ((1 : ℝ) / 2 - ε)
    positivity
  have hprod_N :
      ((c_L / 2) * N ^ ((1 : ℝ) / 2 - ε)) * (C_AB * N ^ ((1 : ℝ) / 2 + ε)) = N := by
    dsimp [C_AB]
    calc
      ((c_L / 2) * N ^ ((1 : ℝ) / 2 - ε)) * ((2 / c_L) * N ^ ((1 : ℝ) / 2 + ε))
        = ((c_L / 2) * (2 / c_L)) * (N ^ ((1 : ℝ) / 2 - ε) * N ^ ((1 : ℝ) / 2 + ε)) := by ring
      _ = 1 * N ^ (((1 : ℝ) / 2 - ε) + ((1 : ℝ) / 2 + ε)) := by
        rw [← Real.rpow_add hNpos]
        congr 1
        field_simp [hcL.ne']
      _ = N := by
        have hexp : ((1 : ℝ) / 2 - ε) + ((1 : ℝ) / 2 + ε) = 1 := by ring
        rw [hexp, Real.rpow_one, one_mul]
  have hAcard : (A.card : ℝ) ≤ C_AB * N ^ ((1 : ℝ) / 2 + ε) := by
    have hmul : ((m_L - 1 : ℕ) : ℝ) * (A.card : ℝ) ≤ (P'.card : ℝ) := by
      exact_mod_cast hA
    have hmul' : ((c_L / 2) * N ^ ((1 : ℝ) / 2 - ε)) * (A.card : ℝ) ≤
        ((c_L / 2) * N ^ ((1 : ℝ) / 2 - ε)) * (C_AB * N ^ ((1 : ℝ) / 2 + ε)) := by
      calc
        ((c_L / 2) * N ^ ((1 : ℝ) / 2 - ε)) * (A.card : ℝ)
          ≤ ((m_L - 1 : ℕ) : ℝ) * (A.card : ℝ) :=
            mul_le_mul_of_nonneg_right hm_half_le (Nat.cast_nonneg _)
        _ ≤ (P'.card : ℝ) := hmul
        _ ≤ N := hP'leN
        _ = ((c_L / 2) * N ^ ((1 : ℝ) / 2 - ε)) * (C_AB * N ^ ((1 : ℝ) / 2 + ε)) := hprod_N.symm
    exact le_of_mul_le_mul_left hmul' hcoeff_pos
  have hBcard : (B.card : ℝ) ≤ C_AB * N ^ ((1 : ℝ) / 2 + ε) := by
    have hmul : ((m_L - 1 : ℕ) : ℝ) * (B.card : ℝ) ≤ (P'.card : ℝ) := by
      exact_mod_cast hB
    have hmul' : ((c_L / 2) * N ^ ((1 : ℝ) / 2 - ε)) * (B.card : ℝ) ≤
        ((c_L / 2) * N ^ ((1 : ℝ) / 2 - ε)) * (C_AB * N ^ ((1 : ℝ) / 2 + ε)) := by
      calc
        ((c_L / 2) * N ^ ((1 : ℝ) / 2 - ε)) * (B.card : ℝ)
          ≤ ((m_L - 1 : ℕ) : ℝ) * (B.card : ℝ) :=
            mul_le_mul_of_nonneg_right hm_half_le (Nat.cast_nonneg _)
        _ ≤ (P'.card : ℝ) := hmul
        _ ≤ N := hP'leN
        _ = ((c_L / 2) * N ^ ((1 : ℝ) / 2 - ε)) * (C_AB * N ^ ((1 : ℝ) / 2 + ε)) := hprod_N.symm
    exact le_of_mul_le_mul_left hmul' hcoeff_pos
  -- Lower bound on |P₀| and non-horizontal incidences
  have hT₁K_le_N : T₁ ^ K ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hroot₁ : 2 / c₁ ≤ N ^ e := by
    have hpow : (T₁ ^ K) ^ e ≤ N ^ e :=
      Real.rpow_le_rpow (by positivity) hT₁K_le_N (le_of_lt hepos)
    have hid : (T₁ ^ K) ^ e = T₁ := by
      calc
        (T₁ ^ K) ^ e = T₁ ^ (K * e) := (Real.rpow_mul (le_of_lt hT₁pos) K e).symm
        _ = T₁ ^ (1 : ℝ) := by
          congr 1
          dsimp [e]
          field_simp [hKne]
        _ = T₁ := Real.rpow_one _
    rw [hid] at hpow
    exact le_trans hT₁ge hpow
  have hT₂a_le_N : T₂ ^ (1 / a) ≤ N :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hroot₂ : 2 / c_P ≤ N ^ a := by
    have hpow : (T₂ ^ (1 / a)) ^ a ≤ N ^ a :=
      Real.rpow_le_rpow (by positivity) hT₂a_le_N (le_of_lt hapos)
    have hid : (T₂ ^ (1 / a)) ^ a = T₂ := by
      calc
        (T₂ ^ (1 / a)) ^ a = T₂ ^ ((1 / a) * a) :=
          (Real.rpow_mul (le_of_lt hT₂pos) (1 / a) a).symm
        _ = T₂ ^ (1 : ℝ) := by
          congr 1
          field_simp [hane]
        _ = T₂ := Real.rpow_one _
    rw [hid] at hpow
    exact le_trans hT₂ge hpow
  have hdeg2 : (2 : ℝ) ≤ c_P * N ^ a := by
    have hmul := mul_le_mul_of_nonneg_left hroot₂ (le_of_lt hcP)
    have hcalc : c_P * (2 / c_P) = 2 := by field_simp [hcP.ne']
    linarith only [hmul, hcalc]
  have hgapN : N ^ ((K₁ + 2) * ε - (1 : ℝ) / 2) ≤ N ^ (-(1 / K)) :=
    Real.rpow_le_rpow_of_exponent_le hNge1 hgap
  have hnegpow : N ^ (-(1 / K)) ≤ c₁ / 2 := by
    rw [show -(1 / K) = -e by rfl, Real.rpow_neg (le_of_lt hNpos)]
    have hrecip : (N ^ e)⁻¹ ≤ (2 / c₁)⁻¹ :=
      inv_anti₀ (by positivity) hroot₁
    have hinv : (2 / c₁)⁻¹ = c₁ / 2 := by field_simp [hc₁.ne']
    simpa [hinv] using hrecip
  have hM_bound : (M_L : ℝ) ≤ (c₁ / 2) * N ^ ((1 : ℝ) - (K₁ + 1) * ε) := by
    have h1 : (M_L : ℝ) ≤ N ^ ((1 : ℝ) / 2 + ε) := hMLupper
    have h2 : N ^ ((1 : ℝ) / 2 + ε) ≤ (c₁ / 2) * N ^ ((1 : ℝ) - (K₁ + 1) * ε) := by
      calc
        N ^ ((1 : ℝ) / 2 + ε) =
            N ^ ((1 : ℝ) - (K₁ + 1) * ε) * N ^ ((K₁ + 2) * ε - (1 : ℝ) / 2) := by
          rw [← Real.rpow_add hNpos]
          congr 1
          ring
        _ ≤ N ^ ((1 : ℝ) - (K₁ + 1) * ε) * (c₁ / 2) :=
          mul_le_mul_of_nonneg_left (le_trans hgapN hnegpow)
            (le_of_lt (Real.rpow_pos_of_pos hNpos _))
        _ = (c₁ / 2) * N ^ ((1 : ℝ) - (K₁ + 1) * ε) := by ring
    exact le_trans h1 h2
  have hG_bound : c₁ * N ^ ((1 : ℝ) - (K₁ + 1) * ε) ≤ (hG_def.card : ℝ) := by
    have hexp : (1 : ℝ) - (K₁ + 1) * ε ≤ (1 : ℝ) - K₁ * ε := by linarith only [hεpos]
    have hmono : N ^ ((1 : ℝ) - (K₁ + 1) * ε) ≤ N ^ ((1 : ℝ) - K₁ * ε) :=
      Real.rpow_le_rpow_of_exponent_le hNge1 hexp
    exact le_trans (mul_le_mul_of_nonneg_left hmono (le_of_lt hc₁)) hGlower0'
  have hGupperR : (hG_def.card : ℝ) ≤ (M_L : ℝ) + (P0.card : ℝ) := by
    exact_mod_cast hGupper
  have hMhalf : (M_L : ℝ) ≤ (hG_def.card : ℝ) / 2 := by linarith only [hM_bound, hG_bound]
  have hP0half : (hG_def.card : ℝ) / 2 ≤ (P0.card : ℝ) := by linarith only [hGupperR, hMhalf]
  have hP0_sharp : (c₁ / 2) * N ^ ((1 : ℝ) - (K₁ + 1) * ε) ≤ (P0.card : ℝ) := by
    have hhalf : (c₁ / 2) * N ^ ((1 : ℝ) - (K₁ + 1) * ε) ≤ (hG_def.card : ℝ) / 2 := by
      linarith only [hG_bound]
    exact le_trans hhalf hP0half
  have hP0_final : c_g * N ^ (1 - K * ε) ≤ (P0.card : ℝ) := by
    have hexp : 1 - K * ε ≤ (1 : ℝ) - (K₁ + 1) * ε := by dsimp [K]; linarith only [hεpos]
    have hmono : N ^ (1 - K * ε) ≤ N ^ ((1 : ℝ) - (K₁ + 1) * ε) :=
      Real.rpow_le_rpow_of_exponent_le hNge1 hexp
    dsimp [c_g]
    exact le_trans (mul_le_mul_of_nonneg_left hmono (by positivity)) hP0_sharp
  let Limg : Finset (ProjLine F) := L.image ψ
  let L0 : Finset (ProjLine F) :=
    Limg.filter fun l => ¬ projIncident (projPt100 F) l
  let Pimg : Finset (ProjPoint F) := P0.image φ
  have hPimg_card_eq : Pimg.card = P0.card :=
    Finset.card_image_of_injective _ φ.injective
  have hPimg_leN : (Pimg.card : ℝ) ≤ N := by
    have hsub : P0.card ≤ P'.card := Finset.card_le_card hP0sub
    have hsubR : (Pimg.card : ℝ) ≤ (P'.card : ℝ) := by
      rw [hPimg_card_eq]
      exact_mod_cast hsub
    exact le_trans hsubR hP'leN
  have hL0_leN : (L0.card : ℝ) ≤ N := by
    have hsub1 : L0.card ≤ Limg.card := Finset.card_filter_le _ _
    have hsub2 : Limg.card ≤ L.card := Finset.card_image_le
    have hleR : (L0.card : ℝ) ≤ (L.card : ℝ) := by exact_mod_cast le_trans hsub1 hsub2
    exact le_trans hleR hL
  have hPimg_grid : ∀ q ∈ Pimg, ∃ a ∈ A, ∃ b ∈ B,
      q = affinePt a b := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    exact hP0grid p hp
  have hL0_nonhoriz : ∀ l ∈ L0, ¬ projIncident (projPt100 F) l :=
    fun _ hl => (Finset.mem_filter.mp hl).2
  have hPimg_final : c_g * N ^ (1 - K * ε) ≤ (Pimg.card : ℝ) := by
    rw [hPimg_card_eq]
    exact hP0_final
  have hcount : ∀ (Q : Finset (ProjPoint F)) (T : Finset (ProjLine F)),
      projIncidences Q T = ∑ q ∈ Q, (T.filter fun l => projIncident q l).card := by
    intro Q T
    unfold projIncidences
    calc
      ((Q ×ˢ T).filter fun pl => projIncident pl.1 pl.2).card =
          ∑ _x ∈ (Q ×ˢ T).filter (fun pl => projIncident pl.1 pl.2), (1 : ℕ) := by
        rw [Finset.card_eq_sum_ones]
      _ = ∑ x ∈ Q ×ˢ T, if projIncident x.1 x.2 then (1 : ℕ) else 0 := by
        rw [Finset.sum_filter]
      _ = ∑ q ∈ Q, ∑ l ∈ T, if projIncident q l then (1 : ℕ) else 0 := by
        rw [Finset.sum_product]
      _ = ∑ q ∈ Q, (T.filter fun l => projIncident q l).card := by
        apply Finset.sum_congr rfl
        intro q _hq
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hψdeg (p : ProjPoint F) :
      (Limg.filter fun l => projIncident (φ p) l).card =
        (L.filter fun l => projIncident p l).card := by
    have hset : (L.filter fun l => projIncident p l).image ψ =
        Limg.filter fun l => projIncident (φ p) l := by
      ext l
      constructor
      · intro hl
        rcases Finset.mem_image.mp hl with ⟨l₀, hl₀, rfl⟩
        have hl₀' := Finset.mem_filter.mp hl₀
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨l₀, hl₀'.1, rfl⟩, (hinc p l₀).mpr hl₀'.2⟩
      · intro hl
        have hl' := Finset.mem_filter.mp hl
        rcases Finset.mem_image.mp hl'.1 with ⟨l₀, hl₀, rfl⟩
        exact Finset.mem_image.mpr
          ⟨l₀, Finset.mem_filter.mpr ⟨hl₀, (hinc p l₀).mp hl'.2⟩, rfl⟩
    rw [← hset]
    exact Finset.card_image_of_injective _ ψ.injective
  have hhoriz (p : ProjPoint F) (hp : p ∈ P0) :
      (Limg.filter fun l =>
        projIncident (projPt100 F) l ∧ projIncident (φ p) l).card ≤ 1 := by
    rcases hP0grid p hp with ⟨x, _hx, y, _hy, hφp⟩
    rw [Finset.card_le_one]
    intro l₁ hl₁ l₂ hl₂
    have hl₁' := Finset.mem_filter.mp hl₁
    have hl₂' := Finset.mem_filter.mp hl₂
    exact Impl.Incidence.ProjectiveGrid.affinePt_at_most_one_horiz_line l₁ l₂ x y
      hl₁'.2.1 hl₂'.2.1
      (by simpa [hφp] using hl₁'.2.2) (by simpa [hφp] using hl₂'.2.2)
  have hfiber (p : ProjPoint F) (hp : p ∈ P0) :
      c_P * N ^ ((1 : ℝ) / 2 - ε) - 1 ≤
        ((L0.filter fun l => projIncident (φ p) l).card : ℝ) := by
    have hdeg := hpointDeg p (hP0sub hp)
    have hψp := hψdeg p
    have hh := hhoriz p hp
    have hsub : (Limg.filter fun l => projIncident (φ p) l) ⊆
        (L0.filter fun l => projIncident (φ p) l) ∪
        (Limg.filter fun l =>
          projIncident (projPt100 F) l ∧ projIncident (φ p) l) := by
      intro l hl
      have hl' := Finset.mem_filter.mp hl
      by_cases hhor : projIncident (projPt100 F) l
      · exact Finset.mem_union.mpr (Or.inr
          (Finset.mem_filter.mpr ⟨hl'.1, hhor, hl'.2⟩))
      · exact Finset.mem_union.mpr (Or.inl
          (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨hl'.1, hhor⟩, hl'.2⟩))
    have hcardle : (Limg.filter fun l => projIncident (φ p) l).card ≤
        (L0.filter fun l => projIncident (φ p) l).card +
        (Limg.filter fun l =>
          projIncident (projPt100 F) l ∧ projIncident (φ p) l).card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hcardleR : ((Limg.filter fun l => projIncident (φ p) l).card : ℝ) ≤
        ((L0.filter fun l => projIncident (φ p) l).card : ℝ) + 1 := by
      have hc1 : ((Limg.filter fun l => projIncident (φ p) l).card : ℝ) ≤
          ((L0.filter fun l => projIncident (φ p) l).card : ℝ) +
          ((Limg.filter fun l =>
            projIncident (projPt100 F) l ∧ projIncident (φ p) l).card : ℝ) := by
        exact_mod_cast hcardle
      have hc2 : ((Limg.filter fun l =>
          projIncident (projPt100 F) l ∧ projIncident (φ p) l).card : ℝ) ≤ 1 := by
        exact_mod_cast hh
      linarith only [hc1, hc2]
    have hfullR : ((Limg.filter fun l => projIncident (φ p) l).card : ℝ) =
        ((L.filter fun l => projIncident p l).card : ℝ) := by
      exact_mod_cast hψp
    linarith only [hdeg, hcardleR, hfullR]
  have hsum_image :
      (∑ q ∈ Pimg, (L0.filter fun l => projIncident q l).card) =
        ∑ p ∈ P0, (L0.filter fun l => projIncident (φ p) l).card := by
    dsimp [Pimg]
    rw [Finset.sum_image]
    intro x _hx y _hy hxy
    exact φ.injective hxy
  have hincR : (P0.card : ℝ) * (c_P * N ^ ((1 : ℝ) / 2 - ε) - 1) ≤
      (projIncidences Pimg L0 : ℝ) := by
    calc
      (P0.card : ℝ) * (c_P * N ^ ((1 : ℝ) / 2 - ε) - 1) =
          ∑ _p ∈ P0, (c_P * N ^ ((1 : ℝ) / 2 - ε) - 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ P0, ((L0.filter fun l => projIncident (φ p) l).card : ℝ) :=
        Finset.sum_le_sum (fun p hp => hfiber p hp)
      _ = ((∑ p ∈ P0, (L0.filter fun l => projIncident (φ p) l).card : ℕ) : ℝ) := by
        simp
      _ = ((∑ q ∈ Pimg, (L0.filter fun l => projIncident q l).card : ℕ) : ℝ) := by
        rw [hsum_image]
      _ = (projIncidences Pimg L0 : ℝ) := by
        rw [hcount Pimg L0]
  have hinc_final : c_i * N ^ ((3 : ℝ) / 2 - K * ε) ≤
      (projIncidences Pimg L0 : ℝ) := by
    have hhalfdeg : c_P * N ^ ((1 : ℝ) / 2 - ε) / 2 ≤
        c_P * N ^ ((1 : ℝ) / 2 - ε) - 1 := by
      linarith only [hdeg2]
    have hpowprod : N ^ ((1 : ℝ) - (K₁ + 1) * ε) * N ^ ((1 : ℝ) / 2 - ε) =
        N ^ ((3 : ℝ) / 2 - (K₁ + 2) * ε) := by
      rw [← Real.rpow_add hNpos]
      congr 1
      ring
    have hKrel : K₁ + 2 = K - 2 := by dsimp [K]; ring
    have hexpK : (3 : ℝ) / 2 - K * ε ≤ (3 : ℝ) / 2 - (K₁ + 2) * ε := by
      rw [hKrel]
      linarith only [hεpos]
    have hmonoK : N ^ ((3 : ℝ) / 2 - K * ε) ≤
        N ^ ((3 : ℝ) / 2 - (K₁ + 2) * ε) :=
      Real.rpow_le_rpow_of_exponent_le hNge1 hexpK
    have hci_eq : c_i = (c₁ / 2) * (c_P / 2) := by
      dsimp [c_i]
      ring
    calc
      c_i * N ^ ((3 : ℝ) / 2 - K * ε) ≤
          c_i * N ^ ((3 : ℝ) / 2 - (K₁ + 2) * ε) :=
        mul_le_mul_of_nonneg_left hmonoK (le_of_lt hcipos)
      _ = ((c₁ / 2) * N ^ ((1 : ℝ) - (K₁ + 1) * ε)) *
            (c_P * N ^ ((1 : ℝ) / 2 - ε) / 2) := by
        rw [hci_eq, ← hpowprod]
        ring
      _ ≤ (P0.card : ℝ) * (c_P * N ^ ((1 : ℝ) / 2 - ε) / 2) :=
        mul_le_mul_of_nonneg_right hP0_sharp (by positivity)
      _ ≤ (P0.card : ℝ) * (c_P * N ^ ((1 : ℝ) / 2 - ε) - 1) :=
        mul_le_mul_of_nonneg_left hhalfdeg (by positivity)
      _ ≤ (projIncidences Pimg L0 : ℝ) := hincR
  exact ⟨Pimg, L0, A, B, hPimg_grid, hL0_nonhoriz, hPimg_leN, hL0_leN,
    hAcard, hBcard, hPimg_final, hinc_final⟩

/-- Collinear triple extraction from high incidences (BKT Section 6, eq. (15)). -/
theorem collinear_triples_from_high_incidences :
    ∃ (C₀ K_exp c₁ C₁ ε_D : ℝ),
      0 < C₀ ∧ 0 < K_exp ∧ 0 < c₁ ∧ 0 < C₁ ∧ 0 < ε_D ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ ε_D →
        ∃ (N₀ : ℝ), 1 < N₀ ∧
          ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F]
            (N : ℝ) (P : Finset (Specs.MainStatement.ProjPoint F))
            (L : Finset (Specs.MainStatement.ProjLine F)),
            N₀ ≤ N →
            (P.card : ℝ) ≤ N →
            (L.card : ℝ) ≤ N →
            C₀ * N ^ ((3 : ℝ) / 2 - ε) ≤ (Specs.MainStatement.projIncidences P L : ℝ) →
            ∃ (A B : Finset F),
              (A.card : ℝ) ≤ C₁ * N ^ ((1 : ℝ) / 2 + K_exp * ε) ∧
              (B.card : ℝ) ≤ C₁ * N ^ ((1 : ℝ) / 2 + K_exp * ε) ∧
              c₁ * N ^ ((3 : ℝ) / 2 - K_exp * ε) ≤
                (((B ×ˢ A ×ˢ A).filter (fun p =>
                  p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ (1 - p.1) * p.2.1 + p.1 * p.2.2 ∈ A)).card : ℝ) := by
  classical
  obtain ⟨C₀, K_g, _c_g, c_i, C_AB, hC₀, hKg, _hcg, hci, hCAB, hgrid⟩ :=
    grid_and_incidence_extraction
  obtain ⟨C_pop, K_pop, c_pop, hCpop, hKpop, hcpop, hpop⟩ :=
    Impl.CollinearTriples.PopularLines.popular_lines
  obtain ⟨C_tc, K₁_tc, K₂_tc, c_tc, hCtc, hK1tc, hK2tc, hctc, htc⟩ :=
    Impl.CollinearTriples.TripleCount.triple_count
  let α : ℝ := K_g + 2
  have hα_gt2 : 2 < α := by dsimp [α]; linarith only [hKg]
  have hα_pos : 0 < α := by linarith only [hα_gt2]
  let β : ℝ := max 2 ((K_pop * α + 1) / K₁_tc)
  have hβ_ge2 : 2 ≤ β := le_max_left _ _
  have hβ_ge_ratio : (K_pop * α + 1) / K₁_tc ≤ β := le_max_right _ _
  have hβ_pos : 0 < β := by linarith only [hβ_ge2]
  let K_exp : ℝ := max 1 (K₂_tc * β)
  have hKexp_ge1 : 1 ≤ K_exp := le_max_left _ _
  have hKexp_ge_tc : K₂_tc * β ≤ K_exp := le_max_right _ _
  have hKexp_pos : 0 < K_exp := by linarith only [hKexp_ge1]
  let c₁ : ℝ := c_tc / 32
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  let C₁ : ℝ := C_AB
  have hC₁_pos : 0 < C₁ := hCAB
  let ε_D : ℝ := min ((1 : ℝ) / 24)
    (min (1 / (2 * K_g)) (min (1 / (4 * K_pop * α)) (1 / (4 * K₂_tc * β))))
  have hεD_pos : 0 < ε_D := by
    dsimp [ε_D]
    positivity
  refine ⟨C₀, K_exp, c₁, C₁, ε_D, hC₀, hKexp_pos, hc₁_pos, hC₁_pos, hεD_pos, ?_⟩
  intro ε hεpos hεle
  have hεle24 : ε ≤ (1 : ℝ) / 24 :=
    le_trans hεle (min_le_left _ _)
  have hεleKg : ε ≤ 1 / (2 * K_g) :=
    le_trans hεle (le_trans (min_le_right _ _) (min_le_left _ _))
  have hεle_pop : ε ≤ 1 / (4 * K_pop * α) :=
    le_trans hεle (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hεle_tc : ε ≤ 1 / (4 * K₂_tc * β) :=
    le_trans hεle (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  let ε_pop : ℝ := α * ε
  have hεpop_pos : 0 < ε_pop := mul_pos hα_pos hεpos
  have hεpop_le : ε_pop ≤ 1 / (4 * K_pop) := by
    dsimp [ε_pop]
    calc
      α * ε ≤ α * (1 / (4 * K_pop * α)) :=
        mul_le_mul_of_nonneg_left hεle_pop (le_of_lt hα_pos)
      _ = 1 / (4 * K_pop) := by
        field_simp [hα_pos.ne', hKpop.ne']
        ring
  let ε_tc : ℝ := β * ε
  have hεtc_pos : 0 < ε_tc := mul_pos hβ_pos hεpos
  have hεtc_le : ε_tc ≤ 1 / (4 * K₂_tc) := by
    dsimp [ε_tc]
    calc
      β * ε ≤ β * (1 / (4 * K₂_tc * β)) :=
        mul_le_mul_of_nonneg_left hεle_tc (le_of_lt hβ_pos)
      _ = 1 / (4 * K₂_tc) := by
        field_simp [hβ_pos.ne', hK2tc.ne']
        ring
  obtain ⟨N₀_g, hN₀g, hgridN⟩ := hgrid ε hεpos hεle24 hεleKg
  obtain ⟨N₀_pop, hN₀pop, hpopN⟩ := hpop ε_pop hεpop_pos hεpop_le
  obtain ⟨N₀_tc, hN₀tc, htcN⟩ := htc ε_tc hεtc_pos hεtc_le
  let M_abs : ℝ := max 1 (max (C_AB / C_pop) (max (C_pop / c_i) (max (C_AB / C_tc) (c_tc / c_pop))))
  have hMabs_ge1 : 1 ≤ M_abs := le_max_left _ _
  have hMabs_pos : 0 < M_abs := by linarith only [hMabs_ge1]
  let N₀ : ℝ := max N₀_g (max N₀_pop (max N₀_tc (M_abs ^ (1 / ε))))
  have hN₀gt1 : 1 < N₀ := lt_of_lt_of_le hN₀g (le_max_left _ _)
  refine ⟨N₀, hN₀gt1, ?_⟩
  intro F _ _ _ N P L hN hP hL hI
  have hNgt1 : 1 < N := lt_of_lt_of_le hN₀gt1 hN
  have hNge1 : (1 : ℝ) ≤ N := le_of_lt hNgt1
  have hNpos : 0 < N := by linarith only [hNgt1]
  have hNg : N₀_g ≤ N := le_trans (le_max_left _ _) hN
  have hNpop : N₀_pop ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNtc : N₀_tc ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
  have hNM : M_abs ^ (1 / ε) ≤ N :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
  obtain ⟨Pimg, L0, A, B, hPimg_grid, hL0_nonhoriz, hPimg_leN, hL0_leN,
      hAcard, hBcard, _hPimg_lower, hinc_lower⟩ :=
    hgridN N P L hNg hP hL hI
  have hMabs_le_Nε : M_abs ≤ N ^ ε := by
    have hpow : (M_abs ^ (1 / ε)) ^ ε ≤ N ^ ε :=
      Real.rpow_le_rpow (by positivity) hNM (le_of_lt hεpos)
    have hid : (M_abs ^ (1 / ε)) ^ ε = M_abs := by
      calc
        (M_abs ^ (1 / ε)) ^ ε = M_abs ^ ((1 / ε) * ε) :=
          (Real.rpow_mul (le_of_lt hMabs_pos) (1 / ε) ε).symm
        _ = M_abs ^ (1 : ℝ) := by
          congr 1
          field_simp [hεpos.ne']
        _ = M_abs := Real.rpow_one _
    rw [hid] at hpow
    exact hpow
  -- Constant absorption for PopularLines
  have hCAB_le_Cpop : C_AB ≤ C_pop * N ^ ε := by
    have hdiv : C_AB / C_pop ≤ N ^ ε :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hMabs_le_Nε
    have hmul := mul_le_mul_of_nonneg_left hdiv (le_of_lt hCpop)
    have hcalc : C_pop * (C_AB / C_pop) = C_AB := by field_simp [hCpop.ne']
    linarith only [hmul, hcalc]
  have hCpop_le_ci : C_pop ≤ c_i * N ^ ε := by
    have hdiv : C_pop / c_i ≤ N ^ ε :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hMabs_le_Nε
    have hmul := mul_le_mul_of_nonneg_left hdiv (le_of_lt hci)
    have hcalc : c_i * (C_pop / c_i) = C_pop := by field_simp [hci.ne']
    linarith only [hmul, hcalc]
  have hBcard_pop : (B.card : ℝ) ≤ C_pop * N ^ ((1 : ℝ) / 2 + ε_pop) := by
    have hα_mul : 2 * ε ≤ ε_pop := by
      dsimp [ε_pop]
      exact mul_le_mul_of_nonneg_right (le_of_lt hα_gt2) (le_of_lt hεpos)
    have hexp : (1 : ℝ) / 2 + 2 * ε ≤ (1 : ℝ) / 2 + ε_pop := by
      linarith only [hα_mul]
    have hmono : N ^ ((1 : ℝ) / 2 + 2 * ε) ≤ N ^ ((1 : ℝ) / 2 + ε_pop) :=
      Real.rpow_le_rpow_of_exponent_le hNge1 hexp
    calc
      (B.card : ℝ) ≤ C_AB * N ^ ((1 : ℝ) / 2 + ε) := hBcard
      _ ≤ (C_pop * N ^ ε) * N ^ ((1 : ℝ) / 2 + ε) :=
        mul_le_mul_of_nonneg_right hCAB_le_Cpop (by positivity)
      _ = C_pop * N ^ ((1 : ℝ) / 2 + 2 * ε) := by
        rw [mul_assoc, ← Real.rpow_add hNpos]
        congr 2
        ring
      _ ≤ C_pop * N ^ ((1 : ℝ) / 2 + ε_pop) :=
        mul_le_mul_of_nonneg_left hmono (le_of_lt hCpop)
  have hinc_pop : C_pop * N ^ ((3 : ℝ) / 2 - ε_pop) ≤ (projIncidences Pimg L0 : ℝ) := by
    have hexp : (3 : ℝ) / 2 - ε_pop + ε ≤ (3 : ℝ) / 2 - K_g * ε := by
      dsimp [ε_pop, α]
      linarith only [hεpos]
    have hmono : N ^ ((3 : ℝ) / 2 - ε_pop + ε) ≤ N ^ ((3 : ℝ) / 2 - K_g * ε) :=
      Real.rpow_le_rpow_of_exponent_le hNge1 hexp
    calc
      C_pop * N ^ ((3 : ℝ) / 2 - ε_pop)
        ≤ (c_i * N ^ ε) * N ^ ((3 : ℝ) / 2 - ε_pop) :=
          mul_le_mul_of_nonneg_right hCpop_le_ci (by positivity)
      _ = c_i * N ^ ((3 : ℝ) / 2 - ε_pop + ε) := by
        rw [mul_assoc, ← Real.rpow_add hNpos]
        congr 2
        ring
      _ ≤ c_i * N ^ ((3 : ℝ) / 2 - K_g * ε) :=
        mul_le_mul_of_nonneg_left hmono (le_of_lt hci)
      _ ≤ (projIncidences Pimg L0 : ℝ) := hinc_lower
  have hPimg_grid_B : ∀ p ∈ Pimg, ∃ b ∈ B, ∃ x : F, p = affinePt x b := by
    intro p hp
    rcases hPimg_grid p hp with ⟨a, _ha, b, hb, rfl⟩
    exact ⟨b, hb, a, rfl⟩
  obtain ⟨L1, b0, b1, hL1sub, hb0B, hb1B, hb0b1, hL1pop, hL1pairs, _huniq⟩ :=
    hpopN N Pimg L0 B hNpop hPimg_grid_B hL0_nonhoriz hPimg_leN hL0_leN hBcard_pop hinc_pop
  -- Constant absorption for TripleCount
  have hCAB_le_Ctc : C_AB ≤ C_tc * N ^ ε := by
    have hdiv : C_AB / C_tc ≤ N ^ ε :=
      le_trans (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hMabs_le_Nε
    have hmul := mul_le_mul_of_nonneg_left hdiv (le_of_lt hCtc)
    have hcalc : C_tc * (C_AB / C_tc) = C_AB := by field_simp [hCtc.ne']
    linarith only [hmul, hcalc]
  have hctc_le_cpop : c_tc ≤ c_pop * N ^ ε := by
    have hdiv : c_tc / c_pop ≤ N ^ ε :=
      le_trans (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hMabs_le_Nε
    have hmul := mul_le_mul_of_nonneg_left hdiv (le_of_lt hcpop)
    have hcalc : c_pop * (c_tc / c_pop) = c_tc := by field_simp [hcpop.ne']
    linarith only [hmul, hcalc]
  have hβ_mul : 2 * ε ≤ ε_tc := by
    dsimp [ε_tc]
    exact mul_le_mul_of_nonneg_right hβ_ge2 (le_of_lt hεpos)
  have hAcard_tc : (A.card : ℝ) ≤ C_tc * N ^ ((1 : ℝ) / 2 + ε_tc) := by
    have hexp : (1 : ℝ) / 2 + 2 * ε ≤ (1 : ℝ) / 2 + ε_tc := by linarith only [hβ_mul]
    have hmono : N ^ ((1 : ℝ) / 2 + 2 * ε) ≤ N ^ ((1 : ℝ) / 2 + ε_tc) :=
      Real.rpow_le_rpow_of_exponent_le hNge1 hexp
    calc
      (A.card : ℝ) ≤ C_AB * N ^ ((1 : ℝ) / 2 + ε) := hAcard
      _ ≤ (C_tc * N ^ ε) * N ^ ((1 : ℝ) / 2 + ε) :=
        mul_le_mul_of_nonneg_right hCAB_le_Ctc (by positivity)
      _ = C_tc * N ^ ((1 : ℝ) / 2 + 2 * ε) := by
        rw [mul_assoc, ← Real.rpow_add hNpos]
        congr 2
        ring
      _ ≤ C_tc * N ^ ((1 : ℝ) / 2 + ε_tc) :=
        mul_le_mul_of_nonneg_left hmono (le_of_lt hCtc)
  have hBcard_tc : (B.card : ℝ) ≤ C_tc * N ^ ((1 : ℝ) / 2 + ε_tc) := by
    have hexp : (1 : ℝ) / 2 + 2 * ε ≤ (1 : ℝ) / 2 + ε_tc := by linarith only [hβ_mul]
    have hmono : N ^ ((1 : ℝ) / 2 + 2 * ε) ≤ N ^ ((1 : ℝ) / 2 + ε_tc) :=
      Real.rpow_le_rpow_of_exponent_le hNge1 hexp
    calc
      (B.card : ℝ) ≤ C_AB * N ^ ((1 : ℝ) / 2 + ε) := hBcard
      _ ≤ (C_tc * N ^ ε) * N ^ ((1 : ℝ) / 2 + ε) :=
        mul_le_mul_of_nonneg_right hCAB_le_Ctc (by positivity)
      _ = C_tc * N ^ ((1 : ℝ) / 2 + 2 * ε) := by
        rw [mul_assoc, ← Real.rpow_add hNpos]
        congr 2
        ring
      _ ≤ C_tc * N ^ ((1 : ℝ) / 2 + ε_tc) :=
        mul_le_mul_of_nonneg_left hmono (le_of_lt hCtc)
  have hKgap_tc : K_pop * ε_pop + ε ≤ K₁_tc * ε_tc := by
    dsimp [ε_pop, ε_tc]
    have hmul := mul_le_mul_of_nonneg_left hβ_ge_ratio (le_of_lt hK1tc)
    have hcalc : K₁_tc * ((K_pop * α + 1) / K₁_tc) = K_pop * α + 1 := by
      field_simp [hK1tc.ne']
    have hle1 : K_pop * α + 1 ≤ K₁_tc * β := by
      rw [hcalc] at hmul
      exact hmul
    calc
      K_pop * (α * ε) + ε = (K_pop * α + 1) * ε := by ring
      _ ≤ (K₁_tc * β) * ε := mul_le_mul_of_nonneg_right hle1 (le_of_lt hεpos)
      _ = K₁_tc * (β * ε) := by ring
  have hL1_nonhoriz : ∀ l ∈ L1, ¬ projIncident (projPt100 F) l :=
    fun l hl => hL0_nonhoriz l (hL1sub hl)
  have hL1pop_tc : ∀ l ∈ L1, c_tc * N ^ ((1 : ℝ) / 2 - K₁_tc * ε_tc) ≤
      (Pimg.filter fun p => projIncident p l).card := by
    intro l hl
    have hexp : (1 : ℝ) / 2 - K₁_tc * ε_tc + ε ≤ (1 : ℝ) / 2 - K_pop * ε_pop := by
      linarith only [hKgap_tc]
    have hmono : N ^ ((1 : ℝ) / 2 - K₁_tc * ε_tc + ε) ≤ N ^ ((1 : ℝ) / 2 - K_pop * ε_pop) :=
      Real.rpow_le_rpow_of_exponent_le hNge1 hexp
    calc
      c_tc * N ^ ((1 : ℝ) / 2 - K₁_tc * ε_tc)
        ≤ (c_pop * N ^ ε) * N ^ ((1 : ℝ) / 2 - K₁_tc * ε_tc) :=
          mul_le_mul_of_nonneg_right hctc_le_cpop (by positivity)
      _ = c_pop * N ^ ((1 : ℝ) / 2 - K₁_tc * ε_tc + ε) := by
        rw [mul_assoc, ← Real.rpow_add hNpos]
        congr 2
        ring
      _ ≤ c_pop * N ^ ((1 : ℝ) / 2 - K_pop * ε_pop) :=
        mul_le_mul_of_nonneg_left hmono (le_of_lt hcpop)
      _ ≤ (Pimg.filter fun p => projIncident p l).card := hL1pop l hl
  have hL1pairs_tc : c_tc * N ^ ((1 : ℝ) - K₁_tc * ε_tc) ≤
      ((L1.filter fun l =>
        (∃ p ∈ Pimg, ∃ x : F,
          p = affinePt x b0 ∧ projIncident p l) ∧
        (∃ p ∈ Pimg, ∃ x : F,
          p = affinePt x b1 ∧ projIncident p l)).card : ℝ) := by
    have hexp : (1 : ℝ) - K₁_tc * ε_tc + ε ≤ (1 : ℝ) - K_pop * ε_pop := by
      linarith only [hKgap_tc]
    have hmono : N ^ ((1 : ℝ) - K₁_tc * ε_tc + ε) ≤ N ^ ((1 : ℝ) - K_pop * ε_pop) :=
      Real.rpow_le_rpow_of_exponent_le hNge1 hexp
    calc
      c_tc * N ^ ((1 : ℝ) - K₁_tc * ε_tc)
        ≤ (c_pop * N ^ ε) * N ^ ((1 : ℝ) - K₁_tc * ε_tc) :=
          mul_le_mul_of_nonneg_right hctc_le_cpop (by positivity)
      _ = c_pop * N ^ ((1 : ℝ) - K₁_tc * ε_tc + ε) := by
        rw [mul_assoc, ← Real.rpow_add hNpos]
        congr 2
        ring
      _ ≤ c_pop * N ^ ((1 : ℝ) - K_pop * ε_pop) :=
        mul_le_mul_of_nonneg_left hmono (le_of_lt hcpop)
      _ ≤ ((L1.filter fun l => _).card : ℝ) := hL1pairs
  obtain ⟨B', T, hB'card, _h0B', _h1B', hTsub, hTlower, hTprop⟩ :=
    htcN N A B Pimg L1 b0 b1 hNtc hPimg_grid hAcard_tc hBcard_tc hb0B hb1B hb0b1
      hL1_nonhoriz hL1pop_tc hL1pairs_tc
  have hε_le_Kexp : ε ≤ K_exp * ε :=
    le_mul_of_one_le_left (le_of_lt hεpos) hKexp_ge1
  refine ⟨A, B', ?_, ?_, ?_⟩
  · have hexp : (1 : ℝ) / 2 + ε ≤ (1 : ℝ) / 2 + K_exp * ε := by
      linarith only [hε_le_Kexp]
    have hmono : N ^ ((1 : ℝ) / 2 + ε) ≤ N ^ ((1 : ℝ) / 2 + K_exp * ε) :=
      Real.rpow_le_rpow_of_exponent_le hNge1 hexp
    dsimp [C₁]
    exact le_trans hAcard (mul_le_mul_of_nonneg_left hmono (le_of_lt hCAB))
  · have hexp : (1 : ℝ) / 2 + ε ≤ (1 : ℝ) / 2 + K_exp * ε := by
      linarith only [hε_le_Kexp]
    have hmono : N ^ ((1 : ℝ) / 2 + ε) ≤ N ^ ((1 : ℝ) / 2 + K_exp * ε) :=
      Real.rpow_le_rpow_of_exponent_le hNge1 hexp
    dsimp [C₁]
    rw [hB'card]
    exact le_trans hBcard (mul_le_mul_of_nonneg_left hmono (le_of_lt hCAB))
  · have hT_filter : T ⊆ (B' ×ˢ A ×ˢ A).filter (fun p =>
        p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ (1 - p.1) * p.2.1 + p.1 * p.2.2 ∈ A) := by
      intro q hq
      exact Finset.mem_filter.mpr ⟨hTsub hq, hTprop q hq⟩
    have hT_le_filter : (T.card : ℝ) ≤
        (((B' ×ˢ A ×ˢ A).filter (fun p =>
          p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ (1 - p.1) * p.2.1 + p.1 * p.2.2 ∈ A)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hT_filter
    have hKtc_le_Kexp : K₂_tc * ε_tc ≤ K_exp * ε := by
      dsimp [ε_tc]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hKexp_ge_tc (le_of_lt hεpos)
    have hexp : (3 : ℝ) / 2 - K_exp * ε ≤ (3 : ℝ) / 2 - K₂_tc * ε_tc := by
      linarith only [hKtc_le_Kexp]
    have hmono : N ^ ((3 : ℝ) / 2 - K_exp * ε) ≤ N ^ ((3 : ℝ) / 2 - K₂_tc * ε_tc) :=
      Real.rpow_le_rpow_of_exponent_le hNge1 hexp
    have hlower : c₁ * N ^ ((3 : ℝ) / 2 - K_exp * ε) ≤ (T.card : ℝ) := by
      dsimp [c₁]
      exact le_trans (mul_le_mul_of_nonneg_left hmono (by positivity)) hTlower
    exact le_trans hlower hT_le_filter

end

end Impl.Incidence.CollinearTriples
