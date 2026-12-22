import BktEstimate.Specs.MainStatement
import BktEstimate.Impl.Combinatorics.SumsetFoundations
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.Floor
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Incidence regularization

Popularity pruning for the two-bushes argument (Bourgain–Katz–Tao, §6).
From a point-line set with \(|P|,|L| \le N\) and at least \(C_0 N^{3/2-\varepsilon}\)
incidences, extract \(P_1 \subseteq P\) and \(L_1 \subseteq L\) on which every surviving
point and line has degree \(\gtrsim N^{1/2-\varepsilon}\), every surviving line has
degree at most \(N^{1/2+\varepsilon}\), and the number of incidences remains
\(\gtrsim N^{3/2-\varepsilon}\).
-/

namespace Impl.Incidence.IncidenceRegularization

open Finset
open scoped BigOperators
open Specs.MainStatement

noncomputable instance {F : Type*} [Field F] : DecidableEq (ProjPoint F) :=
  Classical.decEq _

noncomputable instance {F : Type*} [Field F] : DecidableEq (ProjLine F) :=
  Classical.decEq _

/-- Number of lines of `L` through `p`. -/
noncomputable def pointDeg {F : Type*} [Field F]
    (L : Finset (ProjLine F)) (p : ProjPoint F) : ℕ := by
  classical
  exact (L.filter fun l => projIncident p l).card

/-- Number of points of `P` on `l`. -/
noncomputable def lineDeg {F : Type*} [Field F]
    (P : Finset (ProjPoint F)) (l : ProjLine F) : ℕ := by
  classical
  exact (P.filter fun p => projIncident p l).card

lemma lineDeg_mono {F : Type*} [Field F]
    {P₁ P₂ : Finset (ProjPoint F)} (h : P₁ ⊆ P₂) (l : ProjLine F) :
    lineDeg P₁ l ≤ lineDeg P₂ l := by
  classical
  unfold lineDeg
  exact card_le_card (filter_subset_filter (fun p => projIncident p l) h)

private lemma inc_eq_sum_point {F : Type*} [Field F]
    (P : Finset (ProjPoint F)) (L : Finset (ProjLine F)) :
    projIncidences P L = ∑ p ∈ P, pointDeg L p := by
  classical
  have hprod :
      projIncidences P L =
        ∑ p ∈ P, ∑ l ∈ L, if projIncident p l then 1 else 0 := by
    simp only [projIncidences, card_filter, sum_product]
  have hdeg : ∀ p, pointDeg L p = ∑ l ∈ L, if projIncident p l then 1 else 0 := by
    intro p
    unfold pointDeg
    simp only [card_filter]
  rw [hprod]
  refine sum_congr rfl ?_
  intro p _
  exact (hdeg p).symm

private lemma inc_eq_sum_line {F : Type*} [Field F]
    (P : Finset (ProjPoint F)) (L : Finset (ProjLine F)) :
    projIncidences P L = ∑ l ∈ L, lineDeg P l := by
  classical
  have hprod :
      projIncidences P L =
        ∑ l ∈ L, ∑ p ∈ P, if projIncident p l then 1 else 0 := by
    simp only [projIncidences, card_filter, sum_product_right]
  have hdeg : ∀ l, lineDeg P l = ∑ p ∈ P, if projIncident p l then 1 else 0 := by
    intro l
    unfold lineDeg
    simp only [card_filter]
  rw [hprod]
  refine sum_congr rfl ?_
  intro l _
  exact (hdeg l).symm

private lemma inc_points_sdiff {F : Type*} [Field F]
    {P P' : Finset (ProjPoint F)} (L : Finset (ProjLine F)) (h : P' ⊆ P) :
    projIncidences P L =
      projIncidences P' L + projIncidences (P \ P') L := by
  rw [inc_eq_sum_point, inc_eq_sum_point, inc_eq_sum_point]
  have hs := sum_sdiff (f := fun p => pointDeg L p) h
  calc
    ∑ p ∈ P, pointDeg L p
        = ∑ p ∈ P \ P', pointDeg L p + ∑ p ∈ P', pointDeg L p := hs.symm
    _ = ∑ p ∈ P', pointDeg L p + ∑ p ∈ P \ P', pointDeg L p := Nat.add_comm _ _

private lemma inc_lines_sdiff {F : Type*} [Field F]
    (P : Finset (ProjPoint F)) {L L' : Finset (ProjLine F)} (h : L' ⊆ L) :
    projIncidences P L =
      projIncidences P L' + projIncidences P (L \ L') := by
  rw [inc_eq_sum_line, inc_eq_sum_line, inc_eq_sum_line]
  have hs := sum_sdiff (f := fun l => lineDeg P l) h
  calc
    ∑ l ∈ L, lineDeg P l
        = ∑ l ∈ L \ L', lineDeg P l + ∑ l ∈ L', lineDeg P l := hs.symm
    _ = ∑ l ∈ L', lineDeg P l + ∑ l ∈ L \ L', lineDeg P l := Nat.add_comm _ _

private lemma inc_le_of_pointDeg_le {F : Type*} [Field F]
    (P : Finset (ProjPoint F)) (L : Finset (ProjLine F)) (k : ℕ)
    (h : ∀ p ∈ P, pointDeg L p ≤ k) :
    projIncidences P L ≤ k * P.card := by
  rw [inc_eq_sum_point]
  calc
    ∑ p ∈ P, pointDeg L p ≤ ∑ _p ∈ P, k := sum_le_sum h
    _ = P.card * k := by rw [sum_const, Nat.nsmul_eq_mul]
    _ = k * P.card := Nat.mul_comm _ _

private lemma inc_le_of_lineDeg_le {F : Type*} [Field F]
    (P : Finset (ProjPoint F)) (L : Finset (ProjLine F)) (k : ℕ)
    (h : ∀ l ∈ L, lineDeg P l ≤ k) :
    projIncidences P L ≤ k * L.card := by
  rw [inc_eq_sum_line]
  calc
    ∑ l ∈ L, lineDeg P l ≤ ∑ _l ∈ L, k := sum_le_sum h
    _ = L.card * k := by rw [sum_const, Nat.nsmul_eq_mul]
    _ = k * L.card := Nat.mul_comm _ _

/-- `⌈a⌉ - 1 ≤ a` for `a ≥ 0`, as a real number. -/
private lemma cast_ceil_sub_one_le {a : ℝ} (ha : 0 ≤ a) :
    ((Nat.ceil a - 1 : ℕ) : ℝ) ≤ a := by
  by_cases h0 : Nat.ceil a = 0
  · simp [h0, ha]
  · have hone : 1 ≤ Nat.ceil a := Nat.one_le_iff_ne_zero.mpr h0
    have hcast : ((Nat.ceil a - 1 : ℕ) : ℝ) = (Nat.ceil a : ℝ) - 1 := by
      rw [Nat.cast_sub hone, Nat.cast_one]
    have hlt : (Nat.ceil a : ℝ) < a + 1 := by
      by_contra hge
      push_neg at hge
      have hpred_lt : Nat.ceil a - 1 < Nat.ceil a :=
        Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos
      have hpred_ge : a ≤ ((Nat.ceil a - 1 : ℕ) : ℝ) := by
        rw [hcast]
        linarith
      have hceil : Nat.ceil a ≤ Nat.ceil a - 1 := (Nat.ceil_le).mpr hpred_ge
      omega
    linarith

/-- Delete low-degree points and lines until both sides are regular.

Each deleted element contributes at most `t - 1` incidences, so the total loss is at
most `(t - 1) (|P| + |L|)`. Line degrees only decrease, so an upper bound `M` is kept.
-/
private lemma lowRegular {F : Type*} [Field F]
    (t M : ℕ) (ht : 1 ≤ t)
    (P₀ : Finset (ProjPoint F)) (L₀ : Finset (ProjLine F))
    (hM₀ : ∀ l ∈ L₀, lineDeg P₀ l ≤ M) :
    ∃ (P1 : Finset (ProjPoint F)) (L1 : Finset (ProjLine F)),
      P1 ⊆ P₀ ∧ L1 ⊆ L₀ ∧
      (∀ p ∈ P1, t ≤ pointDeg L1 p) ∧
      (∀ l ∈ L1, t ≤ lineDeg P1 l) ∧
      (∀ l ∈ L1, lineDeg P1 l ≤ M) ∧
      projIncidences P₀ L₀ ≤
        projIncidences P1 L1 + (t - 1) * (P₀.card + L₀.card) := by
  classical
  have key : ∀ n, ∀ (P : Finset (ProjPoint F)) (L : Finset (ProjLine F)),
      P.card + L.card = n →
      (∀ l ∈ L, lineDeg P l ≤ M) →
      ∃ (P1 : Finset (ProjPoint F)) (L1 : Finset (ProjLine F)),
        P1 ⊆ P ∧ L1 ⊆ L ∧
        (∀ p ∈ P1, t ≤ pointDeg L1 p) ∧
        (∀ l ∈ L1, t ≤ lineDeg P1 l) ∧
        (∀ l ∈ L1, lineDeg P1 l ≤ M) ∧
        projIncidences P L ≤
          projIncidences P1 L1 + (t - 1) * (P.card + L.card) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro P L hn hM
      let P' : Finset (ProjPoint F) :=
        P.filter fun p => t ≤ pointDeg L p
      have hP'sub : P' ⊆ P := filter_subset _ _
      by_cases hPeq : P' = P
      · let L' : Finset (ProjLine F) :=
          L.filter fun l => t ≤ lineDeg P l
        have hL'sub : L' ⊆ L := filter_subset _ _
        by_cases hLeq : L' = L
        · refine ⟨P, L, Subset.rfl, Subset.rfl, ?_, ?_, hM, ?_⟩
          · intro p hp
            have hp' : p ∈ P' := by simpa [P', hPeq] using hp
            exact (mem_filter.mp hp').2
          · intro l hl
            have hl' : l ∈ L' := by simpa [L', hLeq] using hl
            exact (mem_filter.mp hl').2
          · exact Nat.le_add_right _ _
        · have hss : L' ⊂ L := (Finset.ssubset_iff_subset_ne).2 ⟨hL'sub, hLeq⟩
          have hcard : L'.card + P.card < n := by
            have : L'.card < L.card := card_lt_card hss
            omega
          have hM' : ∀ l ∈ L', lineDeg P l ≤ M :=
            fun l hl => hM l (hL'sub hl)
          obtain ⟨P1, L1, hP1, hL1, hp, hl, hMf, hI⟩ :=
            ih (P.card + L'.card) (by simpa [Nat.add_comm] using hcard) P L' rfl hM'
          have hdel : ∀ l ∈ L \ L', lineDeg P l ≤ t - 1 := by
            intro l hl
            have hlL : l ∈ L := (mem_sdiff.mp hl).1
            have hlnot : l ∉ L' := (mem_sdiff.mp hl).2
            have hlt : lineDeg P l < t := by
              by_contra hge
              exact hlnot (mem_filter.mpr ⟨hlL, Nat.le_of_not_lt hge⟩)
            exact (Nat.lt_iff_le_pred ht).mp hlt
          have hloss : projIncidences P (L \ L') ≤ (t - 1) * (L \ L').card :=
            inc_le_of_lineDeg_le P (L \ L') (t - 1) hdel
          have hsplit := inc_lines_sdiff P hL'sub
          refine ⟨P1, L1, hP1, hL1.trans hL'sub, hp, hl, hMf, ?_⟩
          calc
            projIncidences P L
                = projIncidences P L' + projIncidences P (L \ L') := hsplit
            _ ≤ (projIncidences P1 L1 + (t - 1) * (P.card + L'.card)) +
                  (t - 1) * (L \ L').card :=
                  Nat.add_le_add hI hloss
            _ = projIncidences P1 L1 + (t - 1) * (P.card + L.card) := by
                  have hcards : P.card + L'.card + (L \ L').card = P.card + L.card := by
                    have hcd := card_sdiff_add_card_eq_card hL'sub
                    omega
                  rw [Nat.add_assoc, ← Nat.mul_add, hcards]
      · have hss : P' ⊂ P := (Finset.ssubset_iff_subset_ne).2 ⟨hP'sub, hPeq⟩
        have hlt : P'.card + L.card < n := by
          have : P'.card < P.card := card_lt_card hss
          omega
        have hM' : ∀ l ∈ L, lineDeg P' l ≤ M := by
          intro l hl
          exact le_trans (lineDeg_mono hP'sub l) (hM l hl)
        obtain ⟨P1, L1, hP1, hL1, hp, hl, hMf, hI⟩ :=
          ih (P'.card + L.card) hlt P' L rfl hM'
        have hdel : ∀ p ∈ P \ P', pointDeg L p ≤ t - 1 := by
          intro p hp
          have hpP : p ∈ P := (mem_sdiff.mp hp).1
          have hpnot : p ∉ P' := (mem_sdiff.mp hp).2
          have hlt_deg : pointDeg L p < t := by
            by_contra hge
            exact hpnot (mem_filter.mpr ⟨hpP, Nat.le_of_not_lt hge⟩)
          exact (Nat.lt_iff_le_pred ht).mp hlt_deg
        have hloss : projIncidences (P \ P') L ≤ (t - 1) * (P \ P').card :=
          inc_le_of_pointDeg_le (P \ P') L (t - 1) hdel
        have hsplit := inc_points_sdiff L hP'sub
        refine ⟨P1, L1, hP1.trans hP'sub, hL1, hp, hl, hMf, ?_⟩
        calc
          projIncidences P L
              = projIncidences P' L + projIncidences (P \ P') L := hsplit
          _ ≤ (projIncidences P1 L1 + (t - 1) * (P'.card + L.card)) +
                (t - 1) * (P \ P').card :=
                Nat.add_le_add hI hloss
          _ = projIncidences P1 L1 + (t - 1) * (P.card + L.card) := by
                have hcards : P'.card + L.card + (P \ P').card = P.card + L.card := by
                  have hcd := card_sdiff_add_card_eq_card hP'sub
                  omega
                rw [Nat.add_assoc, ← Nat.mul_add, hcards]
  exact key (P₀.card + L₀.card) P₀ L₀ rfl hM₀

/-- Lines of degree greater than `N^{1/2+ε}` contribute at most `4 N^{3/2-ε}`
incidences, by the Cauchy–Schwarz bound of `Impl.Combinatorics.SumsetFoundations`. -/
private lemma highIncidences_le
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {ε N : ℝ} {M : ℕ}
    (P : Finset (ProjPoint F)) (H : Finset (ProjLine F))
    (hN : (64 : ℝ) ≤ N) (hεpos : 0 < ε)
    (hP : (P.card : ℝ) ≤ N)
    (hMdef : M = Nat.floor (N ^ ((1 : ℝ) / 2 + ε)))
    (hdeg : ∀ l ∈ H, M + 1 ≤ lineDeg P l) :
    (projIncidences P H : ℝ) ≤ 4 * N ^ ((3 : ℝ) / 2 - ε) := by
  classical
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (by norm_num) hN
  have hN1 : (1 : ℝ) ≤ N := le_trans (by norm_num) hN
  set rUp : ℝ := N ^ ((1 : ℝ) / 2 + ε)
  set pow : ℝ := N ^ ((3 : ℝ) / 2 - ε)
  have hrUp_pos : 0 < rUp := Real.rpow_pos_of_pos hNpos _
  have hpow_pos : 0 < pow := Real.rpow_pos_of_pos hNpos _
  have h64sqrt : (64 : ℝ) ^ ((1 : ℝ) / 2) = 8 := by
    rw [← Real.sqrt_eq_rpow]
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hhalf : (8 : ℝ) ≤ N ^ ((1 : ℝ) / 2) := by
    have hmono : (64 : ℝ) ^ ((1 : ℝ) / 2) ≤ N ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow (by norm_num) hN (by norm_num)
    linarith
  have hrUp8 : (8 : ℝ) ≤ rUp := by
    have hexp : (1 : ℝ) / 2 ≤ (1 : ℝ) / 2 + ε := by linarith
    have hgrow : N ^ ((1 : ℝ) / 2) ≤ rUp :=
      Real.rpow_le_rpow_of_exponent_le hN1 hexp
    linarith
  have hMge : (8 : ℕ) ≤ M := by
    rw [hMdef]
    exact Nat.le_floor hrUp8
  have hMposR : (0 : ℝ) < (M : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 8) hMge)
  have hfloor_gt : rUp - 1 < (M : ℝ) := by
    rw [hMdef]
    have hlt := Nat.lt_succ_floor rUp
    rw [Nat.cast_succ] at hlt
    linarith
  have hM_ge_sub : rUp - 1 ≤ (M : ℝ) := le_of_lt hfloor_gt
  have h78 : (7 / 8 : ℝ) * rUp ≤ rUp - 1 := by
    linarith
  have hM78 : (7 / 8 : ℝ) * rUp ≤ (M : ℝ) := le_trans h78 hM_ge_sub
  have hpow_div : N * N / rUp = pow := by
    have hN2 : N ^ (2 : ℝ) = N * N := by
      have : (2 : ℝ) = 1 + 1 := by norm_num
      rw [this, Real.rpow_add hNpos, Real.rpow_one]
    have hdiv : N ^ (2 : ℝ) / rUp = pow := by
      dsimp [rUp, pow]
      rw [div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hNpos), ← Real.rpow_add hNpos]
      congr 1
      ring
    simpa [hN2] using hdiv
  set I : ℝ := (projIncidences P H : ℝ)
  set h : ℝ := (H.card : ℝ)
  set p : ℝ := (P.card : ℝ)
  set m : ℝ := (M : ℝ)
  set s : ℝ := Real.sqrt h
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s * s = h := by
    rw [← pow_two]
    exact Real.sq_sqrt (Nat.cast_nonneg _)
  have hIcs : I ≤ s * p + s * s := by
    have hcs := Impl.Combinatorics.SumsetFoundations.projIncidences_cauchy_schwarz_right P H
    have hs_rpow : h ^ ((1 : ℝ) / 2) = s := by
      simpa [s] using (Real.sqrt_eq_rpow h).symm
    calc
      I ≤ h ^ ((1 : ℝ) / 2) * p + h := by simpa [I, h, p] using hcs
      _ = s * p + s * s := by rw [hs_rpow, ← hs2]
  have hIlb : (M + 1 : ℝ) * h ≤ I := by
    have hnat : (M + 1) * H.card ≤ projIncidences P H := by
      rw [inc_eq_sum_line]
      have hsum : ∑ l ∈ H, (M + 1) ≤ ∑ l ∈ H, lineDeg P l :=
        sum_le_sum fun l hl => hdeg l hl
      simpa [sum_const, Nat.nsmul_eq_mul, Nat.mul_comm] using hsum
    have hcast := (Nat.cast_le (α := ℝ)).mpr hnat
    rwa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
  have hMs : m * (s * s) ≤ p * s := by
    have hcast : (M + 1 : ℝ) = m + 1 := by simp [m]
    have h1 : (m + 1) * h ≤ I := by simpa [hcast] using hIlb
    have h2 : I ≤ p * s + h := by simpa [mul_comm s p, hs2] using hIcs
    have h3 : (m + 1) * h ≤ p * s + h := le_trans h1 h2
    have h4 : (m + 1) * (s * s) ≤ p * s + s * s := by simpa [hs2, mul_comm] using h3
    nlinarith
  have hs_le : s ≤ p / m := by
    have hmul : m * s ≤ p := by
      have hmul' : m * s * s ≤ p * s := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using hMs
      by_cases hs0 : s = 0
      · simp [hs0, le_of_lt hNpos, p]
      · exact le_of_mul_le_mul_right hmul' (lt_of_le_of_ne hs_nonneg (Ne.symm hs0))
    exact (le_div_iff₀ hMposR).mpr (by simpa [mul_comm] using hmul)
  have hI_alg : I ≤ (p * p / m) * (1 + 1 / m) := by
    have hs_sq : s * s ≤ (p / m) * (p / m) :=
      mul_self_le_mul_self hs_nonneg hs_le
    have hp_s : p * s ≤ p * (p / m) :=
      mul_le_mul_of_nonneg_left hs_le (Nat.cast_nonneg _)
    calc
      I ≤ s * p + s * s := hIcs
      _ = p * s + s * s := by ring
      _ ≤ p * (p / m) + (p / m) * (p / m) := add_le_add hp_s hs_sq
      _ = (p * p / m) * (1 + 1 / m) := by
            field_simp [hMposR.ne']
            ring
  have hone_le : 1 + 1 / m ≤ (9 : ℝ) / 8 := by
    have hm8 : (8 : ℝ) ≤ m := by simpa [m] using (Nat.cast_le (α := ℝ)).mpr hMge
    have hinv : 1 / m ≤ (1 : ℝ) / 8 := by
      rw [one_div, one_div]
      exact inv_anti₀ (by norm_num) hm8
    linarith
  have hfrac : p * p / m ≤ (8 / 7) * pow := by
    have hp2 : p * p ≤ N * N := by
      have hp0 : 0 ≤ p := by positivity
      have hN0 : 0 ≤ N := le_of_lt hNpos
      exact mul_le_mul hP hP hp0 hN0
    have hden : (7 / 8) * rUp ≤ m := hM78
    have hden_pos : 0 < (7 / 8) * rUp := by positivity
    have hdiv1 : N * N / m ≤ N * N / ((7 / 8) * rUp) :=
      div_le_div_of_nonneg_left (mul_nonneg (le_of_lt hNpos) (le_of_lt hNpos)) hden_pos hden
    have hdiv2 : N * N / ((7 / 8) * rUp) = (8 / 7) * (N * N / rUp) := by
      field_simp [hrUp_pos.ne', (show (7 : ℝ) ≠ 0 by norm_num)]
      ring
    calc
      p * p / m ≤ N * N / m :=
        div_le_div_of_nonneg_right hp2 (le_of_lt hMposR)
      _ ≤ N * N / ((7 / 8) * rUp) := hdiv1
      _ = (8 / 7) * (N * N / rUp) := hdiv2
      _ = (8 / 7) * pow := by rw [hpow_div]
  have hprod : (p * p / m) * (1 + 1 / m) ≤ 4 * pow := by
    have hnonneg : 0 ≤ p * p / m := by positivity
    have h78pos : 0 ≤ (8 : ℝ) / 7 := by norm_num
    calc
      (p * p / m) * (1 + 1 / m) ≤ ((8 / 7) * pow) * ((9 : ℝ) / 8) := by
        exact mul_le_mul hfrac hone_le (by positivity : (0 : ℝ) ≤ 1 + 1 / m) (by positivity)
      _ = (9 / 7) * pow := by ring
      _ ≤ 4 * pow := by
            have : (9 : ℝ) / 7 ≤ 4 := by norm_num
            exact mul_le_mul_of_nonneg_right this (le_of_lt hpow_pos)
  exact le_trans hI_alg hprod

/-- Popular bounded-degree subsets retaining a positive proportion of incidences. -/
def RegularizationStatement : Prop :=
  ∃ (C₀ c c_L c_P : ℝ),
    0 < C₀ ∧ 0 < c ∧ 0 < c_L ∧ 0 < c_P ∧
    ∀ (ε : ℝ), 0 < ε → ε ≤ (1 : ℝ) / 24 →
      ∃ (N₀ : ℝ), 1 < N₀ ∧
        ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F]
          (N : ℝ) (P : Finset (ProjPoint F)) (L : Finset (ProjLine F)),
          N₀ ≤ N →
          (P.card : ℝ) ≤ N →
          (L.card : ℝ) ≤ N →
          C₀ * N ^ ((3 : ℝ) / 2 - ε) ≤ (projIncidences P L : ℝ) →
          ∃ (P1 : Finset (ProjPoint F)) (L1 : Finset (ProjLine F)) (M_L : ℕ),
            P1 ⊆ P ∧
            L1 ⊆ L ∧
            (∀ p ∈ P1,
              c_P * N ^ ((1 : ℝ) / 2 - ε) ≤ (pointDeg L1 p : ℝ)) ∧
            (∀ l ∈ L1,
              c_L * N ^ ((1 : ℝ) / 2 - ε) ≤ (lineDeg P1 l : ℝ)) ∧
            (∀ l ∈ L1, lineDeg P1 l ≤ M_L) ∧
            (M_L : ℝ) ≤ N ^ ((1 : ℝ) / 2 + ε) ∧
            c * N ^ ((3 : ℝ) / 2 - ε) ≤ (projIncidences P1 L1 : ℝ)

theorem regularization : RegularizationStatement := by
  refine ⟨16, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro ε hεpos hεle
  refine ⟨64, by norm_num, ?_⟩
  intro F _ _ _ N P L hN hP hL hI
  classical
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (by norm_num) hN
  have hN1 : (1 : ℝ) ≤ N := le_trans (by norm_num) hN
  set rLow : ℝ := N ^ ((1 : ℝ) / 2 - ε)
  set rUp : ℝ := N ^ ((1 : ℝ) / 2 + ε)
  set pow : ℝ := N ^ ((3 : ℝ) / 2 - ε)
  have hrLow_nonneg : 0 ≤ rLow := le_of_lt (Real.rpow_pos_of_pos hNpos _)
  have hpow_pos : 0 < pow := Real.rpow_pos_of_pos hNpos _
  have hexp_nonneg : 0 ≤ (1 : ℝ) / 2 - ε := by linarith
  have hrLow_one : (1 : ℝ) ≤ rLow :=
    Real.one_le_rpow hN1 hexp_nonneg
  set M : ℕ := Nat.floor rUp
  set t : ℕ := Nat.ceil rLow
  have ht : 1 ≤ t := by
    rw [Nat.one_le_iff_ne_zero]
    intro h0
    have : rLow ≤ 0 := by simpa [t, h0] using (Nat.le_ceil rLow)
    linarith
  have ht_le : ((t - 1 : ℕ) : ℝ) ≤ rLow := cast_ceil_sub_one_le hrLow_nonneg
  have hM_le : (M : ℝ) ≤ rUp := Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hNpos _))
  let Lcap : Finset (ProjLine F) := L.filter fun l => lineDeg P l ≤ M
  have hLcap : Lcap ⊆ L := filter_subset _ _
  let H : Finset (ProjLine F) := L \ Lcap
  have hHdeg : ∀ l ∈ H, M + 1 ≤ lineDeg P l := by
    intro l hl
    have hlL : l ∈ L := (mem_sdiff.mp hl).1
    have hlnot : l ∉ Lcap := (mem_sdiff.mp hl).2
    have hgt : M < lineDeg P l := by
      by_contra hle
      exact hlnot (mem_filter.mpr ⟨hlL, Nat.le_of_not_lt hle⟩)
    omega
  have hhigh : (projIncidences P H : ℝ) ≤ 4 * pow :=
    highIncidences_le P H hN hεpos hP rfl hHdeg
  have hsplit := inc_lines_sdiff P hLcap
  have hLcapM : ∀ l ∈ Lcap, lineDeg P l ≤ M := by
    intro l hl
    exact (mem_filter.mp hl).2
  obtain ⟨P1, L1, hP1, hL1, hpdeg, hldeg, hMbound, hloss⟩ :=
    lowRegular t M ht P Lcap hLcapM
  have hlossR : (projIncidences P1 L1 : ℝ) ≥
      (projIncidences P Lcap : ℝ) -
        ((t - 1 : ℕ) : ℝ) * ((P.card + Lcap.card : ℕ) : ℝ) := by
    have hnat := hloss
    have hcast : (projIncidences P Lcap : ℝ) ≤
        (projIncidences P1 L1 : ℝ) +
          ((t - 1 : ℕ) : ℝ) * ((P.card + Lcap.card : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hcardL : (Lcap.card : ℝ) ≤ N := by
    have : Lcap.card ≤ L.card := card_le_card hLcap
    exact le_trans (Nat.cast_le.mpr this) hL
  have hloss_small : ((t - 1 : ℕ) : ℝ) * ((P.card + Lcap.card : ℕ) : ℝ) ≤ 2 * pow := by
    have hsum : ((P.card + Lcap.card : ℕ) : ℝ) = (P.card : ℝ) + (Lcap.card : ℝ) := by
      simp
    have hcards : (P.card : ℝ) + (Lcap.card : ℝ) ≤ N + N := by
      linarith
    have hlowmul : rLow * N = pow := by
      dsimp [rLow, pow]
      calc
        N ^ ((1 : ℝ) / 2 - ε) * N
            = N ^ ((1 : ℝ) / 2 - ε) * N ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = N ^ ((1 : ℝ) / 2 - ε + 1) := by rw [← Real.rpow_add hNpos]
        _ = N ^ ((3 : ℝ) / 2 - ε) := by
              congr 1
              ring
    calc
      ((t - 1 : ℕ) : ℝ) * ((P.card + Lcap.card : ℕ) : ℝ)
          = ((t - 1 : ℕ) : ℝ) * ((P.card : ℝ) + (Lcap.card : ℝ)) := by rw [hsum]
      _ ≤ rLow * (N + N) := by
            exact mul_le_mul ht_le hcards (by positivity) hrLow_nonneg
      _ = rLow * (2 * N) := by ring
      _ = 2 * (rLow * N) := by ring
      _ = 2 * pow := by rw [hlowmul]
  have hhigh_split : (projIncidences P Lcap : ℝ) =
      (projIncidences P L : ℝ) - (projIncidences P H : ℝ) := by
    have hsum : (projIncidences P L : ℝ) =
        (projIncidences P Lcap : ℝ) + (projIncidences P H : ℝ) := by
      simpa [H] using (congrArg (fun n : ℕ => (n : ℝ)) hsplit)
    linarith
  have hcap_lower : (projIncidences P Lcap : ℝ) ≥ 16 * pow - 4 * pow := by
    have hI' : (16 : ℝ) * pow ≤ (projIncidences P L : ℝ) := by
      simpa [pow] using hI
    linarith
  have hfinal : pow ≤ (projIncidences P1 L1 : ℝ) := by
    linarith
  have hpoint : ∀ p ∈ P1, (1 : ℝ) * rLow ≤ (pointDeg L1 p : ℝ) := by
    intro p hp
    have htcast : (t : ℝ) ≤ (pointDeg L1 p : ℝ) := by
      exact_mod_cast hpdeg p hp
    have hceil : rLow ≤ (t : ℝ) := Nat.le_ceil rLow
    have : rLow ≤ (pointDeg L1 p : ℝ) := le_trans hceil htcast
    simpa using this
  have hline : ∀ l ∈ L1, (1 : ℝ) * rLow ≤ (lineDeg P1 l : ℝ) := by
    intro l hl
    have htcast : (t : ℝ) ≤ (lineDeg P1 l : ℝ) := by
      exact_mod_cast hldeg l hl
    have hceil : rLow ≤ (t : ℝ) := Nat.le_ceil rLow
    have : rLow ≤ (lineDeg P1 l : ℝ) := le_trans hceil htcast
    simpa using this
  refine ⟨P1, L1, M, hP1, hL1.trans hLcap, hpoint, hline, hMbound, ?_, ?_⟩
  · simpa [rUp] using hM_le
  · simpa [pow] using hfinal

end Impl.Incidence.IncidenceRegularization
