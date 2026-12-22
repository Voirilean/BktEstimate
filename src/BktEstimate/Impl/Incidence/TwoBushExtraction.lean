import BktEstimate.Specs.MainStatement
import BktEstimate.Impl.Combinatorics.SumsetFoundations
import BktEstimate.Impl.Incidence.IncidenceRegularization
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-bush extraction

Bourgain--Katz--Tao, section 6: the incidence step extracting two points whose
bushes of regular lines have a large common intersection.  We prove the
combinatorial core (a Cauchy--Schwarz / double-counting argument) together with
the projective-geometric input that two distinct projective points determine a
unique projective line.
-/

namespace Impl.Incidence.TwoBushExtraction

open Classical Finset
open scoped BigOperators
open Specs.MainStatement
open Impl.Incidence.IncidenceRegularization

noncomputable section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.deprecated false
set_option maxHeartbeats 1000000

local instance {P : Prop} : Decidable P := Classical.propDecidable P

/-! ## Projective geometry: two points determine a line -/

private def dot3 {F : Type*} [Field F] (u v : Fin 3 → F) : F := ∑ i : Fin 3, u i * v i

private lemma dot3_expand {F : Type*} [Field F] (u v : Fin 3 → F) :
    dot3 u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [dot3, Fin.sum_univ_three]

private def cross3 {F : Type*} [Field F] (u v : Fin 3 → F) : Fin 3 → F :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

private lemma cross3_coord0 {F : Type*} [Field F] (u v : Fin 3 → F) :
    cross3 u v 0 = u 1 * v 2 - u 2 * v 1 := by simp [cross3]
private lemma cross3_coord1 {F : Type*} [Field F] (u v : Fin 3 → F) :
    cross3 u v 1 = u 2 * v 0 - u 0 * v 2 := by simp [cross3]
private lemma cross3_coord2 {F : Type*} [Field F] (u v : Fin 3 → F) :
    cross3 u v 2 = u 0 * v 1 - u 1 * v 0 := by simp [cross3]

private lemma cross_cross {F : Type*} [Field F] (n u v : Fin 3 → F) :
    cross3 n (cross3 u v) = (dot3 n v) • u - (dot3 n u) • v := by
  ext i
  fin_cases i <;>
    simp [cross3_coord0, cross3_coord1, cross3_coord2, dot3_expand, smul_eq_mul, sub_eq_add_neg] <;>
    ring

private lemma cross_coord_zero {F : Type*} [Field F] (u v : Fin 3 → F) (h : cross3 u v = 0) :
    u 1 * v 2 = u 2 * v 1 ∧ u 2 * v 0 = u 0 * v 2 ∧ u 0 * v 1 = u 1 * v 0 := by
  refine ⟨?_, ?_, ?_⟩
  · exact sub_eq_zero.mp (by simpa [cross3_coord0, Pi.zero_apply] using congrFun h 0)
  · exact sub_eq_zero.mp (by simpa [cross3_coord1, Pi.zero_apply] using congrFun h 1)
  · exact sub_eq_zero.mp (by simpa [cross3_coord2, Pi.zero_apply] using congrFun h 2)

private lemma exists_smul_of_cross_eq_zero {F : Type*} [Field F] {u v : Fin 3 → F}
    (hu : u ≠ 0) (h : cross3 u v = 0) : ∃ c : F, v = c • u := by
  obtain ⟨h0, h1, h2⟩ := cross_coord_zero u v h
  by_cases hu0 : u 0 ≠ 0
  · refine ⟨v 0 / u 0, ?_⟩
    ext i
    fin_cases i
    · simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hu0]
    · simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hu0]; linear_combination h2
    · simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hu0]
      have hidx : (⟨2, by decide⟩ : Fin 3) = 2 := by decide
      simp only [hidx]
      linear_combination h1.symm
  · push_neg at hu0
    by_cases hu1 : u 1 ≠ 0
    · refine ⟨v 1 / u 1, ?_⟩
      ext i
      fin_cases i
      · simp only [Pi.smul_apply, smul_eq_mul, hu0]
        have hv0 : v 0 = 0 := by
          have : u 1 * v 0 = 0 := by simpa [hu0] using h2.symm
          exact (mul_eq_zero.mp this).resolve_left hu1
        have hidx : (⟨0, by decide⟩ : Fin 3) = 0 := by decide
        simp only [hidx, hv0, hu0, zero_mul, mul_zero]
      · simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hu1]
      · simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hu1]
        have hidx : (⟨2, by decide⟩ : Fin 3) = 2 := by decide
        simp only [hidx]
        linear_combination h0
    · push_neg at hu1
      have hu2 : u 2 ≠ 0 := by
        intro hz
        apply hu
        ext i
        fin_cases i <;> (first | simp [hu0, hu1, hz])
      refine ⟨v 2 / u 2, ?_⟩
      ext i
      fin_cases i
      · simp only [Pi.smul_apply, smul_eq_mul, hu0]
        have hv0 : v 0 = 0 := by
          have : u 2 * v 0 = 0 := by simpa [hu0] using h1
          exact (mul_eq_zero.mp this).resolve_left hu2
        have hidx : (⟨0, by decide⟩ : Fin 3) = 0 := by decide
        simp only [hidx, hv0, hu0, zero_mul, mul_zero]
      · simp only [Pi.smul_apply, smul_eq_mul, hu1]
        have hv1 : v 1 = 0 := by
          have : u 2 * v 1 = 0 := by simpa [hu1] using h0.symm
          exact (mul_eq_zero.mp this).resolve_left hu2
        have hidx : (⟨1, by decide⟩ : Fin 3) = 1 := by decide
        simp only [hidx, hv1, hu1, zero_mul, mul_zero]
      · simp only [Pi.smul_apply, smul_eq_mul]
        have hidx : (⟨2, by decide⟩ : Fin 3) = 2 := by decide
        simp only [hidx]
        field_simp [hu2]

private lemma projPoint_mk_eq {F : Type*} [Field F] (u v : NonzeroVec3 F) :
    (Quotient.mk (dilationSetoid F) u : ProjPoint F) = Quotient.mk (dilationSetoid F) v ↔
      ∃ c : Fˣ, u.1 = (c : F) • v.1 := by
  simp [Quotient.eq, dilationSetoid]

private lemma projIncident_mk_mk {F : Type*} [Field F] (u v : NonzeroVec3 F) :
    projIncident (Quotient.mk (dilationSetoid F) u) (Quotient.mk (dilationSetoid F) v) ↔
      dot3 u.1 v.1 = 0 := by
  simp [projIncident, dot3]

private lemma projIncident_out_out {F : Type*} [Field F] (p : ProjPoint F) (l : ProjLine F) :
    projIncident p l ↔ dot3 (Quotient.out p).1 (Quotient.out l).1 = 0 := by
  rw [show p = Quotient.mk _ (Quotient.out p) from (Quotient.out_eq p).symm,
      show l = Quotient.mk _ (Quotient.out l) from (Quotient.out_eq l).symm]
  simpa [dot3] using projIncident_mk_mk (Quotient.out p) (Quotient.out l)

private lemma cross_ne_of_ne {F : Type*} [Field F] (u v : NonzeroVec3 F)
    (h : (Quotient.mk (dilationSetoid F) u : ProjPoint F) ≠ Quotient.mk _ v) :
    cross3 u.1 v.1 ≠ 0 := by
  intro hz
  obtain ⟨c, hc⟩ := exists_smul_of_cross_eq_zero u.2 hz
  have hc0 : c ≠ 0 := by
    intro h0
    apply v.2
    simpa [h0] using hc
  apply h
  have hu' : u.1 = (c⁻¹) • v.1 := by
    calc
      u.1 = c⁻¹ • (c • u.1) := by rw [inv_smul_smul₀ hc0]
      _ = c⁻¹ • v.1 := by rw [← hc]
  exact (projPoint_mk_eq u v).mpr ⟨Units.mk0 c⁻¹ (inv_ne_zero hc0), by
    simpa [Units.val_mk0] using hu'⟩

private def joinLine {F : Type*} [Field F] (p q : ProjPoint F) (hpq : p ≠ q) : ProjLine F :=
  Quotient.mk (dilationSetoid F)
    ⟨cross3 (Quotient.out p).1 (Quotient.out q).1,
      cross_ne_of_ne (Quotient.out p) (Quotient.out q) (by
        simpa [Quotient.out_eq] using hpq)⟩

private lemma line_eq_of_two_points {F : Type*} [Field F] (p q : ProjPoint F) (hpq : p ≠ q)
    (l : ProjLine F) (hp : projIncident p l) (hq : projIncident q l) :
    l = joinLine p q hpq := by
  let u := (Quotient.out p).1
  let v := (Quotient.out q).1
  let n := (Quotient.out l).1
  have hcross : cross3 u v ≠ 0 :=
    cross_ne_of_ne (Quotient.out p) (Quotient.out q) (by simpa [Quotient.out_eq] using hpq)
  have hu : dot3 u n = 0 := (projIncident_out_out p l).mp hp
  have hv : dot3 v n = 0 := (projIncident_out_out q l).mp hq
  have horth : cross3 n (cross3 u v) = 0 := by
    rw [cross_cross]
    have hnu : dot3 n u = dot3 u n := by rw [dot3_expand, dot3_expand]; ring
    have hnv : dot3 n v = dot3 v n := by rw [dot3_expand, dot3_expand]; ring
    simp [hnu, hnv, hu, hv]
  obtain ⟨c, hc⟩ := exists_smul_of_cross_eq_zero (Quotient.out l).2 horth
  have hc0 : c ≠ 0 := by
    intro h0
    apply hcross
    simpa [h0] using hc
  have heq : (Quotient.mk (dilationSetoid F) ⟨cross3 u v, hcross⟩ : ProjLine F) =
      Quotient.mk _ (Quotient.out l) :=
    (projPoint_mk_eq _ _).mpr ⟨Units.mk0 c hc0, hc⟩
  rw [show l = Quotient.mk _ (Quotient.out l) from (Quotient.out_eq l).symm]
  simpa [joinLine] using heq.symm

/-- Two distinct projective points lie on at most one common projective line. -/
lemma two_points_unique_line {F : Type*} [Field F] (p q : ProjPoint F) (hpq : p ≠ q)
    (l₁ l₂ : ProjLine F) (hp₁ : projIncident p l₁) (hq₁ : projIncident q l₁)
    (hp₂ : projIncident p l₂) (hq₂ : projIncident q l₂) : l₁ = l₂ := by
  have h₁ := line_eq_of_two_points p q hpq l₁ hp₁ hq₁
  have h₂ := line_eq_of_two_points p q hpq l₂ hp₂ hq₂
  exact h₁.trans h₂.symm

/-! ## The bush of a point -/

/-- A point `p₀` sees at least `(lines through p₀) * (m - 1)` distinct other
points when every line of `L` has at least `m` points of `P`. -/
lemma bush_card_lower {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : Finset (ProjPoint F)) (L : Finset (ProjLine F)) (m : ℕ)
    (hm : ∀ l ∈ L, m ≤ lineDeg P l) (p₀ : ProjPoint F) (hp₀ : p₀ ∈ P) :
    (pointDeg L p₀) * (m - 1) ≤
      (P.filter (fun p => p ≠ p₀ ∧ ∃ l ∈ L, projIncident p₀ l ∧ projIncident p l)).card := by
  classical
  let S : Finset (ProjLine F × ProjPoint F) :=
    ((L.filter fun l => projIncident p₀ l).product P).filter
      (fun lp : ProjLine F × ProjPoint F => projIncident lp.2 lp.1 ∧ lp.2 ≠ p₀)
  let B : Finset (ProjPoint F) :=
    P.filter (fun p => p ≠ p₀ ∧ ∃ l ∈ L, projIncident p₀ l ∧ projIncident p l)
  have hSinj : Set.InjOn (fun lp : ProjLine F × ProjPoint F => lp.2)
      (↑S : Set (ProjLine F × ProjPoint F)) := by
    intro a ha b hb hab
    have ha' := mem_filter.mp ha
    have hb' := mem_filter.mp hb
    have haProd := mem_product.mp ha'.1
    have hbProd := mem_product.mp hb'.1
    have haL : a.1 ∈ L := (mem_filter.mp haProd.1).1
    have haI : projIncident p₀ a.1 := (mem_filter.mp haProd.1).2
    have hbI : projIncident p₀ b.1 := (mem_filter.mp hbProd.1).2
    have haPI : projIncident a.2 a.1 := ha'.2.1
    have hbPI : projIncident b.2 b.1 := hb'.2.1
    have haNe : a.2 ≠ p₀ := ha'.2.2
    have hline : a.1 = b.1 :=
      two_points_unique_line p₀ a.2 (Ne.symm haNe) a.1 b.1 haI haPI hbI (by simpa [hab] using hbPI)
    exact Prod.ext hline hab
  have hSsub : S.image (fun lp => lp.2) ⊆ B := by
    intro p hp
    rcases mem_image.mp hp with ⟨lp, hlps, rfl⟩
    have h' := mem_filter.mp hlps
    have hprod := mem_product.mp h'.1
    have hlL : lp.1 ∈ L := (mem_filter.mp hprod.1).1
    have hlp0 : projIncident p₀ lp.1 := (mem_filter.mp hprod.1).2
    exact mem_filter.mpr ⟨hprod.2, h'.2.2, ⟨lp.1, hlL, hlp0, h'.2.1⟩⟩
  have hcard_le : S.card ≤ B.card := by
    calc
      S.card = (S.image fun lp => lp.2).card := (Finset.card_image_of_injOn hSinj).symm
      _ ≤ B.card := Finset.card_le_card hSsub
  have hS_card : (pointDeg L p₀) * (m - 1) ≤ S.card := by
    let Lf : Finset (ProjLine F) := L.filter fun l => projIncident p₀ l
    have hfilter_eq : ∀ l ∈ Lf,
        (P.filter fun p => projIncident p l ∧ p ≠ p₀).card = lineDeg P l - 1 := by
      intro l hl
      have hlL : l ∈ L := (mem_filter.mp hl).1
      have hinc : projIncident p₀ l := (mem_filter.mp hl).2
      have hset : (P.filter fun p => projIncident p l ∧ p ≠ p₀) =
          (P.filter fun p => projIncident p l).erase p₀ := by
        ext p
        by_cases hpe : p = p₀
        · subst hpe
          simp [hinc]
        · simp [hpe]
      rw [hset, card_erase_of_mem]
      · rfl
      · exact mem_filter.mpr ⟨hp₀, hinc⟩
    have hS_count : S.card = ∑ l ∈ Lf, (P.filter fun p => projIncident p l ∧ p ≠ p₀).card := by
      dsimp [S]
      rw [Finset.card_filter]
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro l hl
      rw [← Finset.card_filter]
    have hsum_lower : ∑ l ∈ Lf, (m - 1) ≤
        ∑ l ∈ Lf, (P.filter fun p => projIncident p l ∧ p ≠ p₀).card := by
      apply Finset.sum_le_sum
      intro l hl
      rw [hfilter_eq l hl]
      exact Nat.sub_le_sub_right (hm l ((mem_filter.mp hl).1)) 1
    calc
      (pointDeg L p₀) * (m - 1) = Lf.card * (m - 1) := by rfl
      _ = ∑ l ∈ Lf, (m - 1) := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
      _ ≤ ∑ l ∈ Lf, (P.filter fun p => projIncident p l ∧ p ≠ p₀).card := hsum_lower
      _ = S.card := hS_count.symm
  exact le_trans hS_card hcard_le

/-! ## Abstract double counting -/

/-- Given a symmetric neighbourhood relation on a finite set `P` in which every
point has at least `K` neighbours, two distinct points share at least
`K² / (2|P|)` common neighbours. -/
lemma exists_common_neighbor_pair {α : Type*} [DecidableEq α]
    (P : Finset α) (Nbr : α → Finset α) (p₀ : α) (hp₀ : p₀ ∈ P)
    (hsub : ∀ p, Nbr p ⊆ P)
    (hsym : ∀ {p q : α}, p ∈ P → q ∈ P → (q ∈ Nbr p ↔ p ∈ Nbr q))
    (K : ℝ) (hK : ∀ p ∈ P, K ≤ (Nbr p).card) (hK2 : 2 ≤ K) :
    ∃ p₁ ∈ P, p₁ ≠ p₀ ∧ K ^ 2 / (2 * (P.card : ℝ)) ≤ ((Nbr p₀ ∩ Nbr p₁).card : ℝ) := by
  classical
  let E : Finset α := P.erase p₀
  have hcard_inter : ∀ q : α, ((Nbr p₀ ∩ Nbr q).card : ℝ) =
      ∑ x ∈ Nbr p₀, if x ∈ Nbr q then (1 : ℝ) else 0 := by
    intro q
    rw [← Finset.filter_mem_eq_inter, Finset.card_filter]
    simp
  have hsumP : (∑ q ∈ P, ((Nbr p₀ ∩ Nbr q).card : ℝ)) =
      ∑ x ∈ Nbr p₀, ((Nbr x).card : ℝ) := by
    calc
      (∑ q ∈ P, ((Nbr p₀ ∩ Nbr q).card : ℝ))
          = ∑ q ∈ P, ∑ x ∈ Nbr p₀, if x ∈ Nbr q then (1 : ℝ) else 0 := by
              apply Finset.sum_congr rfl
              intro q hq
              exact hcard_inter q
      _ = ∑ x ∈ Nbr p₀, ∑ q ∈ P, if x ∈ Nbr q then (1 : ℝ) else 0 := by
              rw [Finset.sum_comm]
      _ = ∑ x ∈ Nbr p₀, ((Nbr x).card : ℝ) := by
              apply Finset.sum_congr rfl
              intro x hx
              have hxP : x ∈ P := hsub p₀ hx
              have hset : (P.filter fun q => x ∈ Nbr q) = Nbr x := by
                ext q
                simp only [mem_filter]
                constructor
                · intro hq
                  exact (hsym hq.1 hxP).mp hq.2
                · intro hqx
                  exact ⟨hsub x hqx, (hsym (hsub x hqx) hxP).mpr hqx⟩
              rw [← hset]
              rw [Finset.card_filter]
              simp
  have h1 : (K : ℝ) * (Nbr p₀).card ≤ ∑ x ∈ Nbr p₀, ((Nbr x).card : ℝ) := by
    calc
      (K : ℝ) * (Nbr p₀).card = ∑ x ∈ Nbr p₀, K := by
        rw [Finset.sum_const]
        simp [nsmul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ Nbr p₀, ((Nbr x).card : ℝ) := by
        apply Finset.sum_le_sum
        intro x hx
        exact hK x (hsub p₀ hx)
  have hsumP_lower : K ^ 2 ≤ ∑ x ∈ Nbr p₀, ((Nbr x).card : ℝ) := by
    have hcard0 : K ≤ (Nbr p₀).card := hK p₀ hp₀
    nlinarith
  have hsumE : K ^ 2 / 2 ≤ ∑ q ∈ E, ((Nbr p₀ ∩ Nbr q).card : ℝ) := by
    have herase := Finset.sum_erase_add P (fun q => ((Nbr p₀ ∩ Nbr q).card : ℝ)) hp₀
    have hdiag : ((Nbr p₀ ∩ Nbr p₀).card : ℝ) = (Nbr p₀).card := by simp
    have hsumE_eq : ∑ q ∈ E, ((Nbr p₀ ∩ Nbr q).card : ℝ) =
        ∑ q ∈ P, ((Nbr p₀ ∩ Nbr q).card : ℝ) - (Nbr p₀).card := by
      dsimp [E]
      linarith
    rw [hsumP] at hsumE_eq
    have hcard0 : K ≤ (Nbr p₀).card := hK p₀ hp₀
    have hcard0_nonneg : (0 : ℝ) ≤ (Nbr p₀).card := by positivity
    rw [hsumE_eq]
    nlinarith
  have hEne : E.Nonempty := by
    have hcard0 : K ≤ (Nbr p₀).card := hK p₀ hp₀
    have hle : (Nbr p₀).card ≤ P.card := card_le_card (hsub p₀)
    have hcard2R : (2 : ℝ) ≤ (P.card : ℝ) :=
      le_trans hK2 (le_trans hcard0 (by exact_mod_cast hle))
    have hcard2 : 2 ≤ P.card := by exact_mod_cast hcard2R
    dsimp [E]
    rw [← Finset.card_pos]
    rw [card_erase_of_mem hp₀]
    omega
  have hExist : ∃ p₁ ∈ E, K ^ 2 / (2 * (P.card : ℝ)) ≤ ((Nbr p₀ ∩ Nbr p₁).card : ℝ) := by
    by_contra hno
    push_neg at hno
    have hsum_lt : (∑ q ∈ E, ((Nbr p₀ ∩ Nbr q).card : ℝ)) <
        ∑ q ∈ E, K ^ 2 / (2 * (P.card : ℝ)) := by
      apply Finset.sum_lt_sum
      · intro q hq
        exact le_of_lt (hno q hq)
      · rcases hEne with ⟨q, hq⟩
        exact ⟨q, hq, hno q hq⟩
    have hPcard_pos : (0 : ℝ) < (P.card : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr ⟨p₀, hp₀⟩)
    have hconst_nonneg : 0 ≤ K ^ 2 / (2 * (P.card : ℝ)) := by positivity
    have hEcard_le : (E.card : ℝ) ≤ (P.card : ℝ) := by
      exact_mod_cast card_le_card (Finset.erase_subset p₀ P)
    have hconst_le : (∑ q ∈ E, K ^ 2 / (2 * (P.card : ℝ))) ≤ K ^ 2 / 2 := by
      rw [Finset.sum_const]
      simp only [nsmul_eq_mul]
      calc
        (E.card : ℝ) * (K ^ 2 / (2 * (P.card : ℝ)))
            ≤ (P.card : ℝ) * (K ^ 2 / (2 * (P.card : ℝ))) :=
              mul_le_mul_of_nonneg_right hEcard_le hconst_nonneg
        _ = K ^ 2 / 2 := by field_simp [hPcard_pos.ne']; ring
    linarith
  rcases hExist with ⟨p₁, hp₁E, hp₁⟩
  refine ⟨p₁, Finset.mem_of_mem_erase hp₁E, ?_, hp₁⟩
  exact Finset.ne_of_mem_erase hp₁E

/-! ## Two-bush statement -/

/-- Two-bush extraction, with the regularized incidence hypotheses.  The
conclusion asks for two distinct popular points `p₀, p₁` such that many points
of `P` are joined to both of them by lines of `L`. -/
def TwoBushStatement : Prop :=
  ∃ (c₁ K₁ : ℝ), 0 < c₁ ∧ 0 < K₁ ∧
    ∀ (ε : ℝ), 0 < ε → ε ≤ (1 : ℝ) / 24 →
      ∃ (N₀ : ℝ), 1 < N₀ ∧
        ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F]
          (N : ℝ) (P : Finset (ProjPoint F)) (L : Finset (ProjLine F)) (M_L : ℕ),
          N₀ ≤ N →
          (P.card : ℝ) ≤ N →
          (L.card : ℝ) ≤ N →
          (16 : ℝ) * N ^ ((3 : ℝ) / 2 - ε) ≤ (projIncidences P L : ℝ) →
          (∀ p ∈ P, N ^ ((1 : ℝ) / 2 - ε) ≤ (pointDeg L p : ℝ)) →
          (∀ l ∈ L, N ^ ((1 : ℝ) / 2 - ε) ≤ (lineDeg P l : ℝ)) →
          (∀ l ∈ L, lineDeg P l ≤ M_L) →
          (M_L : ℝ) ≤ N ^ ((1 : ℝ) / 2 + ε) →
          ∃ (p₀ p₁ : ProjPoint F) (P' : Finset (ProjPoint F)) (L' : Finset (ProjLine F)),
            p₀ ∈ P' ∧ p₁ ∈ P' ∧ p₀ ≠ p₁ ∧
            P' ⊆ P ∧ L' ⊆ L ∧
            (∀ l ∈ L', Nat.floor (N ^ ((1 : ℝ) / 2 - ε)) ≤ lineDeg P' l ∧
              lineDeg P' l ≤ M_L) ∧
            (∀ p ∈ P', N ^ ((1 : ℝ) / 2 - ε) ≤ (pointDeg L' p : ℝ)) ∧
            c₁ * N ^ (1 - K₁ * ε) ≤
              ((P'.filter fun p =>
                (∃ l ∈ L', projIncident p l ∧ projIncident p₀ l) ∧
                (∃ l ∈ L', projIncident p l ∧ projIncident p₁ l)).card : ℝ)

theorem two_bush_extraction : TwoBushStatement := by
  refine ⟨(1 : ℝ) / 1000, 6, by norm_num, by norm_num, ?_⟩
  intro ε hεpos hεle
  refine ⟨(2 : ℝ) ^ (24 : ℕ), by norm_num, ?_⟩
  intro F _ _ _ N P L M_L hN hP hL hI hpdeg hldeg hMdeg hMup
  classical
  have hNpos : (0 : ℝ) < N := by
    have : (1 : ℝ) < N := lt_of_lt_of_le (by norm_num) hN
    linarith
  have hN1 : (1 : ℝ) ≤ N := le_of_lt (lt_of_lt_of_le (by norm_num) hN)
  let a : ℝ := (1 : ℝ) / 2 - ε
  have ha_nonneg : 0 ≤ a := by dsimp [a]; linarith
  have hrpos : 0 < N ^ a := Real.rpow_pos_of_pos hNpos a
  have hr1 : (1 : ℝ) ≤ N ^ a := Real.one_le_rpow hN1 ha_nonneg
  have hN64 : (64 : ℝ) ≤ N := by
    exact le_trans (by norm_num : (64 : ℝ) ≤ (2 : ℝ) ^ (24 : ℕ)) hN
  have hbase_pow : ((2 : ℝ) ^ (24 : ℕ)) ^ ((11 : ℝ) / 24) = (2 : ℝ) ^ (11 : ℕ) := by
    have h := Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) ((24 : ℕ) : ℝ) ((11 : ℝ) / 24)
    have h' : (2 : ℝ) ^ (((24 : ℕ) : ℝ) * ((11 : ℝ) / 24)) =
        (2 : ℝ) ^ ((11 : ℕ) : ℝ) := by norm_num
    rw [h'] at h
    simp only [Real.rpow_natCast] at h
    exact h.symm
  have hr_lower : (2 : ℝ) ^ (11 : ℕ) ≤ N ^ a := by
    have hexp : (11 : ℝ) / 24 ≤ a := by dsimp [a]; linarith
    calc
      (2 : ℝ) ^ (11 : ℕ) = ((2 : ℝ) ^ (24 : ℕ)) ^ ((11 : ℝ) / 24) := hbase_pow.symm
      _ ≤ N ^ ((11 : ℝ) / 24) := Real.rpow_le_rpow (by positivity) hN (by norm_num)
      _ ≤ N ^ a := Real.rpow_le_rpow_of_exponent_le hN1 hexp
  have hr8 : (8 : ℝ) ≤ N ^ a := by
    exact le_trans (by norm_num : (8 : ℝ) ≤ (2 : ℝ) ^ (11 : ℕ)) hr_lower
  let m : ℕ := Nat.floor (N ^ a)
  have hm_le : (m : ℝ) ≤ N ^ a := by dsimp [m]; exact Nat.floor_le (le_of_lt hrpos)
  have hm_ge8 : (8 : ℕ) ≤ m := by dsimp [m]; exact Nat.le_floor hr8
  have hm1 : (1 : ℕ) ≤ m := le_trans (by norm_num) hm_ge8
  have hline_m : ∀ l ∈ L, m ≤ lineDeg P l := by
    intro l hl
    have hreal : (m : ℝ) ≤ (lineDeg P l : ℝ) := le_trans hm_le (hldeg l hl)
    exact_mod_cast hreal
  have hPne : P.Nonempty := by
    by_contra hne
    have hPempty : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hincnat : projIncidences P L = 0 := by simp [projIncidences, hPempty]
    have hinc0 : (projIncidences P L : ℝ) = 0 := by simp [hincnat]
    have hpowpos : 0 < N ^ ((3 : ℝ) / 2 - ε) := Real.rpow_pos_of_pos hNpos _
    linarith
  rcases hPne with ⟨p₀, hp₀⟩
  let Nbr : ProjPoint F → Finset (ProjPoint F) := fun p =>
    P.filter (fun q => q ≠ p ∧ ∃ l ∈ L, projIncident p l ∧ projIncident q l)
  have hNbr_sub : ∀ p, Nbr p ⊆ P := by
    intro p q hq
    exact (mem_filter.mp hq).1
  have hNbr_sym : ∀ {p q : ProjPoint F}, p ∈ P → q ∈ P → (q ∈ Nbr p ↔ p ∈ Nbr q) := by
    intro p q hp hq
    dsimp [Nbr]
    simp only [mem_filter]
    constructor
    · rintro ⟨hqP, hqne, l, hlL, hpl, hql⟩
      exact ⟨hp, Ne.symm hqne, ⟨l, hlL, hql, hpl⟩⟩
    · rintro ⟨hpP, hpne, l, hlL, hql, hpl⟩
      exact ⟨hq, Ne.symm hpne, ⟨l, hlL, hpl, hql⟩⟩
  have hBush : ∀ p ∈ P, (pointDeg L p) * (m - 1) ≤ (Nbr p).card := by
    intro p hp
    dsimp [Nbr]
    exact bush_card_lower P L m hline_m p hp
  let K : ℝ := (m : ℝ) * ((m : ℝ) - 1)
  have hK2 : (2 : ℝ) ≤ K := by
    dsimp [K]
    have hm8r : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge8
    nlinarith
  have hK : ∀ p ∈ P, K ≤ (Nbr p).card := by
    intro p hp
    have hb := hBush p hp
    have hpm : (m : ℝ) ≤ (pointDeg L p : ℝ) := le_trans hm_le (hpdeg p hp)
    have hKpoint : K ≤ (pointDeg L p : ℝ) * ((m : ℝ) - 1) := by
      dsimp [K]
      exact mul_le_mul_of_nonneg_right hpm (by
        have hm8r : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge8
        linarith)
    have hbR : ((pointDeg L p * (m - 1) : ℕ) : ℝ) ≤ (Nbr p).card := by exact_mod_cast hb
    have hcast : ((pointDeg L p * (m - 1) : ℕ) : ℝ) =
        (pointDeg L p : ℝ) * ((m : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hm1, Nat.cast_one]
    rw [hcast] at hbR
    exact le_trans hKpoint hbR
  obtain ⟨p₁, hp₁P, hp₁ne, hpair⟩ :=
    exists_common_neighbor_pair P Nbr p₀ hp₀ hNbr_sub hNbr_sym K hK hK2
  refine ⟨p₀, p₁, P, L, hp₀, hp₁P, Ne.symm hp₁ne, Subset.rfl, Subset.rfl, ?_, ?_, ?_⟩
  · intro l hl
    exact ⟨hline_m l hl, hMdeg l hl⟩
  · intro p hp
    exact hpdeg p hp
  · let G : Finset (ProjPoint F) := P.filter fun p =>
      (∃ l ∈ L, projIncident p l ∧ projIncident p₀ l) ∧
      (∃ l ∈ L, projIncident p l ∧ projIncident p₁ l)
    have hsubset : Nbr p₀ ∩ Nbr p₁ ⊆ G := by
      intro p hp
      have h0 := (mem_inter.mp hp).1
      have h1 := (mem_inter.mp hp).2
      have h0' := mem_filter.mp h0
      have h1' := mem_filter.mp h1
      rcases h0'.2.2 with ⟨l₀, hl₀L, hp₀l₀, hpl₀⟩
      rcases h1'.2.2 with ⟨l₁, hl₁L, hp₁l₁, hpl₁⟩
      exact mem_filter.mpr ⟨h0'.1, ⟨⟨l₀, hl₀L, hpl₀, hp₀l₀⟩, ⟨l₁, hl₁L, hpl₁, hp₁l₁⟩⟩⟩
    have hcardG : ((Nbr p₀ ∩ Nbr p₁).card : ℝ) ≤ (G.card : ℝ) := by
      exact_mod_cast card_le_card hsubset
    have hpairG : K ^ 2 / (2 * (P.card : ℝ)) ≤ (G.card : ℝ) := le_trans hpair hcardG
    -- lower bound on m in terms of N^a
    have hm_lower : (7 / 8 : ℝ) * N ^ a ≤ (m : ℝ) := by
      have hlt : N ^ a < (m : ℝ) + 1 := by
        simpa [m] using (Nat.lt_floor_add_one (N ^ a))
      nlinarith
    -- K ≥ (1/4) (N^a)^2
    have hK_ge : (1 / 4 : ℝ) * (N ^ a) ^ 2 ≤ K := by
      have hsq : ((7 / 8 : ℝ) * N ^ a) ^ 2 ≤ (m : ℝ) ^ 2 := by
        nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ (7 / 8 : ℝ) * N ^ a) hm_lower]
      have hm8r : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge8
      have hKm : (m : ℝ) ^ 2 / 2 ≤ K := by
        dsimp [K]
        nlinarith
      have hcoef : (1 / 4 : ℝ) * (N ^ a) ^ 2 ≤ ((7 / 8 : ℝ) * N ^ a) ^ 2 / 2 := by
        nlinarith [sq_nonneg (N ^ a)]
      nlinarith
    have hKsq_ge : ((1 / 4 : ℝ) * (N ^ a) ^ 2) ^ 2 ≤ K ^ 2 := by
      nlinarith [mul_self_le_mul_self
        (by positivity : 0 ≤ (1 / 4 : ℝ) * (N ^ a) ^ 2) hK_ge]
    -- power identity
    have hpow4 : (N ^ a) ^ 4 / N = N ^ (1 - 4 * ε) := by
      have hpow4' : (N ^ a) ^ 4 = N ^ (a * 4) := by
        calc
          (N ^ a) ^ 4 = (N ^ a) ^ ((4 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
          _ = N ^ (a * 4) := (Real.rpow_mul (le_of_lt hNpos) a (4 : ℝ)).symm
      rw [hpow4']
      have hsub := Real.rpow_sub hNpos (a * 4) (1 : ℝ)
      rw [Real.rpow_one] at hsub
      rw [← hsub]
      congr 1
      dsimp [a]
      ring
    have hcoef_eq : ((1 / 4 : ℝ) * (N ^ a) ^ 2) ^ 2 / (2 * N) =
        (1 / 32 : ℝ) * N ^ (1 - 4 * ε) := by
      calc
        ((1 / 4 : ℝ) * (N ^ a) ^ 2) ^ 2 / (2 * N) =
            (1 / 32 : ℝ) * ((N ^ a) ^ 4 / N) := by ring
        _ = (1 / 32 : ℝ) * N ^ (1 - 4 * ε) := by rw [hpow4]
    have hpow_le : N ^ (1 - 6 * ε) ≤ N ^ (1 - 4 * ε) := by
      apply Real.rpow_le_rpow_of_exponent_le hN1
      nlinarith
    have hfirst : (1 / 1000 : ℝ) * N ^ (1 - 6 * ε) ≤
        ((1 / 4 : ℝ) * (N ^ a) ^ 2) ^ 2 / (2 * N) := by
      rw [hcoef_eq]
      have hpos : 0 ≤ N ^ (1 - 4 * ε) := le_of_lt (Real.rpow_pos_of_pos hNpos _)
      nlinarith
    have hPcard_pos : (0 : ℝ) < (P.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨p₀, hp₀⟩
    have hden : 2 * (P.card : ℝ) ≤ 2 * N := by nlinarith [hP]
    have hdiv1 : K ^ 2 / (2 * N) ≤ K ^ 2 / (2 * (P.card : ℝ)) := by
      exact div_le_div_of_nonneg_left (sq_nonneg K) (by positivity) hden
    have hK2div : ((1 / 4 : ℝ) * (N ^ a) ^ 2) ^ 2 / (2 * N) ≤ K ^ 2 / (2 * N) := by
      exact div_le_div_of_nonneg_right hKsq_ge (by positivity)
    have htotal : (1 / 1000 : ℝ) * N ^ (1 - 6 * ε) ≤ (G.card : ℝ) := by
      calc
        (1 / 1000 : ℝ) * N ^ (1 - 6 * ε)
            ≤ ((1 / 4 : ℝ) * (N ^ a) ^ 2) ^ 2 / (2 * N) := hfirst
        _ ≤ K ^ 2 / (2 * N) := hK2div
        _ ≤ K ^ 2 / (2 * (P.card : ℝ)) := hdiv1
        _ ≤ (G.card : ℝ) := hpairG
    simpa [G, a] using htotal

end

end Impl.Incidence.TwoBushExtraction
