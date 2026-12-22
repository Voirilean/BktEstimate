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

/-!
# Popular non-horizontal lines through two common grid heights

Bourgain--Katz--Tao, Section 6 (pages 16--17).  We work in the normalized
affine chart: points of `Pimg` lie in rows indexed by `B ⊆ F`, and lines of
`L0` miss `[1:0:0]`, hence meet each row at most once
(`Impl.Incidence.ProjectiveGrid.nonhoriz_line_at_most_one_on_row`).

From `incidences(Pimg, L0) ≥ N^(3/2-ε)`, `|L0|, |Pimg| ≤ N` and
`|B| ≤ N^(1/2+ε)` we extract popular lines `L1` (each seeing `Ω(N^(1/2-ε))`
points of `Pimg`) and two heights `b0 ≠ b1` in `B` met by `Ω(N^(1-ε))` lines
of `L1`, each with unique witness points at the two heights.
-/

set_option maxHeartbeats 2000000

namespace Impl.CollinearTriples.PopularLines

open Classical
open Specs.MainStatement
open Impl.Incidence.ProjectiveGrid (affinePt projPt100)
open scoped BigOperators

noncomputable section

/-- The popular-lines statement in the normalized grid chart. -/
def Statement : Prop :=
  ∃ (C K c : ℝ), 0 < C ∧ 0 < K ∧ 0 < c ∧
    ∀ (ε : ℝ), 0 < ε → ε ≤ (1 : ℝ) / (4 * K) →
      ∃ (N₀ : ℝ), 1 < N₀ ∧
        ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F]
          (N : ℝ) (Pimg : Finset (ProjPoint F)) (L0 : Finset (ProjLine F))
          (B : Finset F),
          N₀ ≤ N →
          (∀ p ∈ Pimg, ∃ b ∈ B, ∃ x : F, p = affinePt x b) →
          (∀ l ∈ L0, ¬ projIncident (projPt100 F) l) →
          (Pimg.card : ℝ) ≤ N →
          (L0.card : ℝ) ≤ N →
          (B.card : ℝ) ≤ C * N ^ ((1 : ℝ) / 2 + ε) →
          C * N ^ ((3 : ℝ) / 2 - ε) ≤ (projIncidences Pimg L0 : ℝ) →
          ∃ (L1 : Finset (ProjLine F)) (b0 b1 : F),
            L1 ⊆ L0 ∧ b0 ∈ B ∧ b1 ∈ B ∧ b0 ≠ b1 ∧
            (∀ l ∈ L1,
              c * N ^ ((1 : ℝ) / 2 - K * ε) ≤
                (Pimg.filter fun p => projIncident p l).card) ∧
            c * N ^ ((1 : ℝ) - K * ε) ≤
              ((L1.filter fun l =>
                (∃ p ∈ Pimg, ∃ x : F,
                  p = affinePt x b0 ∧ projIncident p l) ∧
                (∃ p ∈ Pimg, ∃ x : F,
                  p = affinePt x b1 ∧ projIncident p l)).card : ℝ) ∧
            (∀ l ∈ L1, ∀ p ∈ Pimg, ∀ q ∈ Pimg, ∀ x y : F,
              p = affinePt x b0 →
              q = affinePt y b0 →
              projIncident p l → projIncident q l → p = q)

theorem popular_lines : Statement := by
  classical
  refine ⟨1, 40, (1 : ℝ) / 16, by norm_num, by norm_num, by norm_num, ?_⟩
  intro ε hεpos hεle
  norm_num at hεle
  let N₀ : ℝ := (2 : ℝ) ^ (160 : ℕ)
  have hN₀gt1 : 1 < N₀ := by norm_num [N₀]
  refine ⟨N₀, hN₀gt1, ?_⟩
  intro F _ _ _ N Pimg L0 B hN hgrid hnonhoriz hPcard hLcard hBcard hI
  have hNpos : 0 < N := by linarith
  have hNge1 : (1 : ℝ) ≤ N := le_of_lt (lt_of_lt_of_le hN₀gt1 hN)
  have hBcard' : (B.card : ℝ) ≤ N ^ ((1 : ℝ) / 2 + ε) := by simpa using hBcard
  have hI'0 : N ^ ((3 : ℝ) / 2 - ε) ≤ (projIncidences Pimg L0 : ℝ) := by simpa using hI

  -- Incidences as a sum over lines.
  have hcountL : ∀ (Q : Finset (ProjPoint F)) (T : Finset (ProjLine F)),
      projIncidences Q T = ∑ l in T, (Q.filter fun p => projIncident p l).card := by
    intro Q T
    unfold projIncidences
    calc
      ((Q ×ˢ T).filter fun pl => projIncident pl.1 pl.2).card =
          ∑ pl in (Q ×ˢ T).filter (fun pl => projIncident pl.1 pl.2), (1 : ℕ) := by
        rw [Finset.card_eq_sum_ones]
      _ = ∑ pl in Q ×ˢ T, if projIncident pl.1 pl.2 then (1 : ℕ) else 0 := by
        rw [Finset.sum_filter]
      _ = ∑ p in Q, ∑ l in T, if projIncident p l then (1 : ℕ) else 0 := by
        exact Finset.sum_product' Q T (fun p l => if projIncident p l then (1 : ℕ) else 0)
      _ = ∑ l in T, ∑ p in Q, if projIncident p l then (1 : ℕ) else 0 := by
        rw [Finset.sum_comm]
      _ = ∑ l in T, (Q.filter fun p => projIncident p l).card := by
        apply Finset.sum_congr rfl
        intro l hl
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]

  let deg : ProjLine F → ℕ := fun l => (Pimg.filter fun p => projIncident p l).card
  have hIposR : 0 < (projIncidences Pimg L0 : ℝ) := by
    have hp : 0 < N ^ ((3 : ℝ) / 2 - ε) := Real.rpow_pos_of_pos hNpos _
    linarith
  have hIpos : 0 < projIncidences Pimg L0 := by exact_mod_cast hIposR
  have hL0ne : L0.Nonempty := by
    by_contra hne
    have hempty : L0 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [projIncidences, hempty] at hIpos
  have hL0cardpos : (0 : ℝ) < (L0.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr hL0ne)

  -- Step 1: popularity among lines.
  let t : ℝ := (projIncidences Pimg L0 : ℝ) / (2 * (L0.card : ℝ))
  let L1 : Finset (ProjLine F) := L0.filter fun l => t ≤ (deg l : ℝ)
  have htpos : 0 < t := by dsimp [t]; positivity
  have ht_mul : t * (L0.card : ℝ) = (projIncidences Pimg L0 : ℝ) / 2 := by
    dsimp [t]
    field_simp [hL0cardpos.ne']
    ring
  have hsum_split := Finset.sum_filter_add_sum_filter_not
    (s := L0) (p := fun l => t ≤ (deg l : ℝ)) (f := fun l => (deg l : ℝ))
  have hnot_le : (∑ l in L0.filter (fun l => ¬ t ≤ (deg l : ℝ)), (deg l : ℝ))
      ≤ t * (L0.card : ℝ) := by
    calc
      (∑ l in L0.filter (fun l => ¬ t ≤ (deg l : ℝ)), (deg l : ℝ)) ≤
          ∑ l in L0.filter (fun l => ¬ t ≤ (deg l : ℝ)), t := by
        apply Finset.sum_le_sum
        intro l hl
        exact le_of_lt (not_le.mp (Finset.mem_filter.mp hl).2)
      _ = ((L0.filter (fun l => ¬ t ≤ (deg l : ℝ))).card : ℝ) * t := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (L0.card : ℝ) * t := by
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (le_of_lt htpos)
      _ = t * (L0.card : ℝ) := by ring
  have hsumL1 : (projIncidences Pimg L0 : ℝ) / 2 ≤
      (projIncidences Pimg L1 : ℝ) := by
    have hsum_l0 : (∑ l in L0, (deg l : ℝ)) = (projIncidences Pimg L0 : ℝ) := by
      have := hcountL Pimg L0
      exact_mod_cast this.symm
    have hsum_l1 : (∑ l in L1, (deg l : ℝ)) = (projIncidences Pimg L1 : ℝ) := by
      have := hcountL Pimg L1
      exact_mod_cast this.symm
    dsimp [L1] at hsum_split hsum_l1 ⊢
    nlinarith

  have ht_lower : (1 : ℝ) / 2 * N ^ ((1 : ℝ) / 2 - ε) ≤ t := by
    have hden : 2 * (L0.card : ℝ) ≤ 2 * N := by nlinarith
    have hI' : N ^ ((3 : ℝ) / 2 - ε) ≤ (projIncidences Pimg L0 : ℝ) := by linarith
    have hpowid : N ^ ((3 : ℝ) / 2 - ε) = N * N ^ ((1 : ℝ) / 2 - ε) := by
      rw [show (3 : ℝ) / 2 - ε = 1 + ((1 : ℝ) / 2 - ε) by ring]
      rw [Real.rpow_add hNpos, Real.rpow_one]
    have hnumden : N ^ ((3 : ℝ) / 2 - ε) * (2 * (L0.card : ℝ)) ≤
        (projIncidences Pimg L0 : ℝ) * (2 * N) := by
      exact mul_le_mul hI' hden (by positivity) (by positivity)
    have hprodpos : 0 < 2 * (L0.card : ℝ) := by positivity
    have hN2pos : 0 < 2 * N := by positivity
    have hdiv : N ^ ((3 : ℝ) / 2 - ε) / (2 * N) ≤
        (projIncidences Pimg L0 : ℝ) / (2 * (L0.card : ℝ)) :=
      (div_le_div_iff₀ hN2pos hprodpos).mpr hnumden
    have hdiv_eq : N ^ ((3 : ℝ) / 2 - ε) / (2 * N) =
        (1 : ℝ) / 2 * N ^ ((1 : ℝ) / 2 - ε) := by
      rw [hpowid]
      field_simp [hNpos.ne']
      ring
    dsimp [t]
    rwa [hdiv_eq] at hdiv
  have hdeg_lower : ∀ l ∈ L1, (1 : ℝ) / 2 * N ^ ((1 : ℝ) / 2 - ε) ≤ (deg l : ℝ) := by
    intro l hl
    have hl1 : t ≤ (deg l : ℝ) := (Finset.mem_filter.mp hl).2
    exact le_trans ht_lower hl1

  -- Heights of grid points, and injectivity on a non-horizontal line.
  let bOf : ProjPoint F → F := fun p =>
    if hp : p ∈ Pimg then Classical.choose (hgrid p hp) else Classical.arbitrary F
  have bOf_mem : ∀ p, p ∈ Pimg → bOf p ∈ B := by
    intro p hp
    dsimp [bOf]
    rw [dif_pos hp]
    exact (Classical.choose_spec (hgrid p hp)).1
  have bOf_repr : ∀ p, p ∈ Pimg → ∃ x : F,
      p = affinePt x (bOf p) := by
    intro p hp
    dsimp [bOf]
    rw [dif_pos hp]
    exact (Classical.choose_spec (hgrid p hp)).2
  have hinj_bOf : ∀ l, l ∈ L1 →
      Set.InjOn bOf (↑(Pimg.filter fun p => projIncident p l) : Set (ProjPoint F)) := by
    intro l hl p hp q hq heq
    have hp' := Finset.mem_filter.mp hp
    have hq' := Finset.mem_filter.mp hq
    rcases bOf_repr p hp'.1 with ⟨x, hpx⟩
    rcases bOf_repr q hq'.1 with ⟨y, hqy⟩
    have hnon : ¬ projIncident (projPt100 F) l :=
      hnonhoriz l (Finset.mem_filter.mp hl).1
    have hxy : x = y :=
      Impl.Incidence.ProjectiveGrid.nonhoriz_line_at_most_one_on_row l x y (bOf p) hnon
        (by rw [← hpx]; exact hp'.2) (by rw [heq, ← hqy]; exact hq'.2)
    rw [hpx, hqy, hxy, heq]

  let meets : F → ProjLine F → Prop := fun b l =>
    ∃ p ∈ Pimg, ∃ x : F,
      p = affinePt x b ∧ projIncident p l
  let mu : F → ℕ := fun b => (L1.filter fun l => meets b l).card

  have hdeg_le_rows : ∀ l ∈ L1, deg l ≤ (B.filter fun b => meets b l).card := by
    intro l hl
    let S : Finset (ProjPoint F) := Pimg.filter fun p => projIncident p l
    have himg : S.image bOf ⊆ B.filter fun b => meets b l := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨p, hpS, rfl⟩
      have hp' := Finset.mem_filter.mp hpS
      refine Finset.mem_filter.mpr ⟨bOf_mem p hp'.1, ?_⟩
      rcases bOf_repr p hp'.1 with ⟨x, hpx⟩
      exact ⟨p, hp'.1, x, hpx, hp'.2⟩
    calc
      deg l = S.card := rfl
      _ = (S.image bOf).card := (Finset.card_image_of_injOn (hinj_bOf l hl)).symm
      _ ≤ (B.filter fun b => meets b l).card := Finset.card_le_card himg

  have hswap : (∑ l in L1, (B.filter fun b => meets b l).card) =
      ∑ b in B, (L1.filter fun l => meets b l).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
  have hsum_mu : (∑ l in L1, deg l) ≤ ∑ b in B, mu b := by
    calc
      (∑ l in L1, deg l) ≤ ∑ l in L1, (B.filter fun b => meets b l).card :=
        Finset.sum_le_sum (fun l hl => hdeg_le_rows l hl)
      _ = ∑ b in B, (L1.filter fun l => meets b l).card := hswap
      _ = ∑ b in B, mu b := by rfl
  have hX : (1 : ℝ) / 2 * N ^ ((3 : ℝ) / 2 - ε) ≤
      (∑ b in B, (mu b : ℝ)) := by
    have hsum_l1 : (∑ l in L1, (deg l : ℝ)) = (projIncidences Pimg L1 : ℝ) := by
      have := hcountL Pimg L1
      exact_mod_cast this.symm
    have hcast : (∑ l in L1, (deg l : ℝ)) ≤ ∑ b in B, (mu b : ℝ) := by
      exact_mod_cast hsum_mu
    linarith

  have hBne : B.Nonempty := by
    by_contra hne
    have hempty : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hz : (∑ b in B, (mu b : ℝ)) = 0 := by simp [hempty]
    have hp : 0 < N ^ ((3 : ℝ) / 2 - ε) := Real.rpow_pos_of_pos hNpos _
    linarith
  have hpowsplit : N ^ ((1 : ℝ) - 2 * ε) * N ^ ((1 : ℝ) / 2 + ε) =
      N ^ ((3 : ℝ) / 2 - ε) := by
    rw [← Real.rpow_add hNpos]
    congr 1
    ring
  have hb0_exists : ∃ b0 ∈ B, (1 : ℝ) / 2 * N ^ ((1 : ℝ) - 2 * ε) ≤ (mu b0 : ℝ) := by
    by_contra hno
    push_neg at hno
    obtain ⟨b, hb⟩ := hBne
    have hsum_lt : (∑ b in B, (mu b : ℝ)) <
        ∑ b in B, ((1 : ℝ) / 2 * N ^ ((1 : ℝ) - 2 * ε)) :=
      Finset.sum_lt_sum (fun b hb => le_of_lt (hno b hb)) ⟨b, hb, hno b hb⟩
    have hconst : (∑ b in B, ((1 : ℝ) / 2 * N ^ ((1 : ℝ) - 2 * ε))) =
        (B.card : ℝ) * ((1 : ℝ) / 2 * N ^ ((1 : ℝ) - 2 * ε)) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hup := mul_le_mul_of_nonneg_right hBcard'
      (by positivity : 0 ≤ (1 : ℝ) / 2 * N ^ ((1 : ℝ) - 2 * ε))
    nlinarith
  obtain ⟨b0, hb0B, hb0mu⟩ := hb0_exists

  let L2 : Finset (ProjLine F) := L1.filter fun l => meets b0 l
  have hL2card : (1 : ℝ) / 2 * N ^ ((1 : ℝ) - 2 * ε) ≤ (L2.card : ℝ) := by
    simpa [L2, mu] using hb0mu
  have hrow_le : ∀ l ∈ L2, (B.filter fun b => meets b l).card ≤
      1 + ((B.erase b0).filter fun b => meets b l).card := by
    intro l hl
    by_cases hb : meets b0 l
    · have hset : (B.filter fun b => meets b l) =
          insert b0 ((B.erase b0).filter fun b => meets b l) := by
        ext b
        constructor
        · intro hbm
          by_cases hbeq : b = b0
          · exact Finset.mem_insert.mpr (Or.inl hbeq)
          · have hbm' := Finset.mem_filter.mp hbm
            exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
              ⟨Finset.mem_erase.mpr ⟨hbeq, hbm'.1⟩, hbm'.2⟩))
        · intro hbi
          rcases Finset.mem_insert.mp hbi with hbeq | hbf
          · rw [hbeq]
            exact Finset.mem_filter.mpr ⟨hb0B, hb⟩
          · have hbf' := Finset.mem_filter.mp hbf
            exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hbf'.1).2, hbf'.2⟩
      rw [hset, Finset.card_insert_of_not_mem]
      · omega
      · simp
    · have hset : (B.filter fun b => meets b l) =
          (B.erase b0).filter fun b => meets b l := by
        ext b
        constructor
        · intro hbm
          have hbm' := Finset.mem_filter.mp hbm
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨by intro hbeq; subst hbeq; exact hb hbm'.2, hbm'.1⟩, hbm'.2⟩
        · intro hbf
          have hbf' := Finset.mem_filter.mp hbf
          exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hbf'.1).2, hbf'.2⟩
      rw [hset]
      omega

  have hNpow4 : (4 : ℝ) ≤ N ^ ((1 : ℝ) / 2 - ε) := by
    have hexp : (1 : ℝ) / 4 ≤ (1 : ℝ) / 2 - ε := by linarith
    have hmono : N ^ ((1 : ℝ) / 4) ≤ N ^ ((1 : ℝ) / 2 - ε) :=
      Real.rpow_le_rpow_of_exponent_le hNge1 hexp
    have hbase : ((2 : ℝ) ^ (160 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) = (2 : ℝ) ^ (40 : ℕ) := by
      rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2) 160 ((1 : ℝ) / 4)]
      norm_num
    have hbasege : (4 : ℝ) ≤ ((2 : ℝ) ^ (160 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [hbase]
      norm_num
    have hN0le : ((2 : ℝ) ^ (160 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ N ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (by norm_num) hN (by norm_num)
    linarith

  have hsumdeg_L2 : (L2.card : ℝ) * ((1 : ℝ) / 2 * N ^ ((1 : ℝ) / 2 - ε)) ≤
      ∑ l in L2, (deg l : ℝ) := by
    calc
      (L2.card : ℝ) * ((1 : ℝ) / 2 * N ^ ((1 : ℝ) / 2 - ε)) =
          ∑ l in L2, ((1 : ℝ) / 2 * N ^ ((1 : ℝ) / 2 - ε)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ l in L2, (deg l : ℝ) := by
        apply Finset.sum_le_sum
        intro l hl
        exact hdeg_lower l (Finset.mem_filter.mp hl).1

  have hper : ∀ l ∈ L2, (deg l : ℝ) - 1 ≤
      (((B.erase b0).filter fun b => meets b l).card : ℝ) := by
    intro l hl
    have hr := hrow_le l hl
    have hrR : ((B.filter fun b => meets b l).card : ℝ) ≤
        1 + (((B.erase b0).filter fun b => meets b l).card : ℝ) := by
      exact_mod_cast hr
    have hdegrows : (deg l : ℝ) ≤ ((B.filter fun b => meets b l).card : ℝ) := by
      exact_mod_cast hdeg_le_rows l (Finset.mem_filter.mp hl).1
    linarith
  have hQsum : (∑ l in L2, (deg l : ℝ)) - (L2.card : ℝ) ≤
      ∑ l in L2, (((B.erase b0).filter fun b => meets b l).card : ℝ) := by
    have hs := Finset.sum_le_sum hper
    simpa [Finset.sum_sub_distrib] using hs
  have hswap2 : (∑ l in L2, (((B.erase b0).filter fun b => meets b l).card : ℝ)) =
      ∑ b in B.erase b0, (((L2.filter fun l => meets b l).card : ℕ) : ℝ) := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum, Nat.cast_one]
    rw [Finset.sum_comm]

  have hQ : (1 : ℝ) / 8 * N ^ ((3 : ℝ) / 2 - 3 * ε) ≤
      ∑ b in B.erase b0, (((L2.filter fun l => meets b l).card : ℕ) : ℝ) := by
    have hm1 : (1 : ℝ) / 4 * N ^ ((1 : ℝ) / 2 - ε) ≤
        (1 : ℝ) / 2 * N ^ ((1 : ℝ) / 2 - ε) - 1 := by linarith [hNpow4]
    have hpow : N ^ ((1 : ℝ) - 2 * ε) * N ^ ((1 : ℝ) / 2 - ε) =
        N ^ ((3 : ℝ) / 2 - 3 * ε) := by
      rw [← Real.rpow_add hNpos]
      congr 1
      ring
    have hconst : (1 : ℝ) / 8 * N ^ ((3 : ℝ) / 2 - 3 * ε) =
        ((1 : ℝ) / 2 * N ^ ((1 : ℝ) - 2 * ε)) *
          ((1 : ℝ) / 4 * N ^ ((1 : ℝ) / 2 - ε)) := by
      rw [← hpow]
      ring
    have hmul : ((1 : ℝ) / 2 * N ^ ((1 : ℝ) - 2 * ε)) *
          ((1 : ℝ) / 4 * N ^ ((1 : ℝ) / 2 - ε)) ≤
        (L2.card : ℝ) * ((1 : ℝ) / 2 * N ^ ((1 : ℝ) / 2 - ε) - 1) := by
      exact mul_le_mul hL2card hm1 (by positivity) (by positivity)
    have hmid : (L2.card : ℝ) * ((1 : ℝ) / 2 * N ^ ((1 : ℝ) / 2 - ε) - 1) ≤
        (∑ l in L2, (deg l : ℝ)) - (L2.card : ℝ) := by
      have hp : 0 ≤ (L2.card : ℝ) := by positivity
      nlinarith [hsumdeg_L2]
    rw [hconst]
    calc
      ((1 : ℝ) / 2 * N ^ ((1 : ℝ) - 2 * ε)) *
          ((1 : ℝ) / 4 * N ^ ((1 : ℝ) / 2 - ε)) ≤
          (∑ l in L2, (deg l : ℝ)) - (L2.card : ℝ) := le_trans hmul hmid
      _ ≤ ∑ l in L2, (((B.erase b0).filter fun b => meets b l).card : ℝ) := hQsum
      _ = ∑ b in B.erase b0, (((L2.filter fun l => meets b l).card : ℕ) : ℝ) := hswap2

  have hB2ne : (B.erase b0).Nonempty := by
    by_contra hne
    have hempty : B.erase b0 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hz : (∑ b in B.erase b0,
        (((L2.filter fun l => meets b l).card : ℕ) : ℝ)) = 0 := by simp [hempty]
    have hp : 0 < N ^ ((3 : ℝ) / 2 - 3 * ε) := Real.rpow_pos_of_pos hNpos _
    linarith
  have hpowsplit2 : N ^ ((1 : ℝ) - 4 * ε) * N ^ ((1 : ℝ) / 2 + ε) =
      N ^ ((3 : ℝ) / 2 - 3 * ε) := by
    rw [← Real.rpow_add hNpos]
    congr 1
    ring
  have hb1_exists : ∃ b1 ∈ B.erase b0,
      (1 : ℝ) / 8 * N ^ ((1 : ℝ) - 4 * ε) ≤
        (((L2.filter fun l => meets b1 l).card : ℕ) : ℝ) := by
    by_contra hno
    push_neg at hno
    obtain ⟨b, hb⟩ := hB2ne
    have hsum_lt : (∑ b in B.erase b0,
        (((L2.filter fun l => meets b l).card : ℕ) : ℝ)) <
        ∑ b in B.erase b0, ((1 : ℝ) / 8 * N ^ ((1 : ℝ) - 4 * ε)) :=
      Finset.sum_lt_sum (fun b hb => le_of_lt (hno b hb)) ⟨b, hb, hno b hb⟩
    have hconst : (∑ b in B.erase b0, ((1 : ℝ) / 8 * N ^ ((1 : ℝ) - 4 * ε))) =
        ((B.erase b0).card : ℝ) * ((1 : ℝ) / 8 * N ^ ((1 : ℝ) - 4 * ε)) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hcardle0 : ((B.erase b0).card : ℝ) ≤ (B.card : ℝ) := by
      exact_mod_cast Finset.card_erase_le
    have hcardle : ((B.erase b0).card : ℝ) ≤ N ^ ((1 : ℝ) / 2 + ε) :=
      le_trans hcardle0 hBcard'
    have hup := mul_le_mul_of_nonneg_right hcardle
      (by positivity : 0 ≤ (1 : ℝ) / 8 * N ^ ((1 : ℝ) - 4 * ε))
    nlinarith

  obtain ⟨b1, hb1erase, hb1count⟩ := hb1_exists
  have hb1B : b1 ∈ B := (Finset.mem_erase.mp hb1erase).2
  have hb0b1 : b0 ≠ b1 := (Finset.mem_erase.mp hb1erase).1.symm
  let Lf : Finset (ProjLine F) := L2.filter fun l => meets b1 l
  have hLfcard : (1 : ℝ) / 8 * N ^ ((1 : ℝ) - 4 * ε) ≤ (Lf.card : ℝ) := by
    simpa [Lf] using hb1count

  have hLf_eq :
      (Lf.filter fun l =>
        (∃ p ∈ Pimg, ∃ x : F,
          p = affinePt x b0 ∧ projIncident p l) ∧
        (∃ p ∈ Pimg, ∃ x : F,
          p = affinePt x b1 ∧ projIncident p l)) = Lf := by
    ext l
    simp only [Finset.mem_filter]
    constructor
    · intro h
      exact h.1
    · intro hlLf
      have hlL2 : l ∈ L2 := (Finset.mem_filter.mp hlLf).1
      exact ⟨hlLf, (Finset.mem_filter.mp hlL2).2, (Finset.mem_filter.mp hlLf).2⟩

  refine ⟨Lf, b0, b1, ?_, hb0B, hb1B, hb0b1, ?_, ?_, ?_⟩
  · intro l hl
    have hlL2 : l ∈ L2 := (Finset.mem_filter.mp hl).1
    have hlL1 : l ∈ L1 := (Finset.mem_filter.mp hlL2).1
    exact (Finset.mem_filter.mp hlL1).1
  · intro l hl
    have hlL1 : l ∈ L1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).1
    have hexp : (1 : ℝ) / 2 - 40 * ε ≤ (1 : ℝ) / 2 - ε := by nlinarith [hεpos]
    have hmono : N ^ ((1 : ℝ) / 2 - 40 * ε) ≤ N ^ ((1 : ℝ) / 2 - ε) :=
      Real.rpow_le_rpow_of_exponent_le hNge1 hexp
    have hd := hdeg_lower l hlL1
    nlinarith
  · rw [hLf_eq]
    have hexp : (1 : ℝ) - 40 * ε ≤ (1 : ℝ) - 4 * ε := by nlinarith [hεpos]
    have hmono : N ^ ((1 : ℝ) - 40 * ε) ≤ N ^ ((1 : ℝ) - 4 * ε) :=
      Real.rpow_le_rpow_of_exponent_le hNge1 hexp
    nlinarith
  · intro l hl p q hp hq x y hpx hqy hpin hqin
    have hlL2 : l ∈ L2 := (Finset.mem_filter.mp hl).1
    have hlL1 : l ∈ L1 := (Finset.mem_filter.mp hlL2).1
    have hlL0 : l ∈ L0 := (Finset.mem_filter.mp hlL1).1
    have hnon : ¬ projIncident (projPt100 F) l := hnonhoriz l hlL0
    have hxy : x = y := Impl.Incidence.ProjectiveGrid.nonhoriz_line_at_most_one_on_row l x y b0 hnon
      (by rw [← hpx]; exact hpin) (by rw [← hqy]; exact hqin)
    rw [hpx, hqy, hxy]

end
end Impl.CollinearTriples.PopularLines
