import BktEstimate.Specs.WolffGeometry
import BktEstimate.Impl.Applications.Wolff.AffineGeometry.Main
import BktEstimate.Impl.Applications.Wolff.TransversalSurface.Main
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Impl.Applications.Wolff.Nonconcentration.Main

open Specs.MainStatement Specs.WolffGeometry
open Impl.Applications.Wolff.AffineGeometry.Main (line_card line_eq line_in_plane)
open Impl.Applications.Wolff.TransversalSurface.Main (transversal_surface)
open Finset

variable {F : Type} [DecidableEq F]

private noncomputable def degree (M : Family F) (p : Point F) : ℝ :=
  ((M.filter fun l => p ∈ l).card : ℝ)

private theorem sum_degree (M : Family F) (P : Finset (Point F)) :
    (∑ p ∈ P, degree M p) = ∑ l ∈ M, ((P.filter fun p => p ∈ l).card : ℝ) := by
  simp only [degree, ← sum_boole]
  exact sum_comm

variable [Field F] [Fintype F]

/-- Count ordered pairs of lines through a point, retaining the diagonal contribution. -/
private theorem degree_square_sum (T : Family F) (P : Finset (Point F)) (q : ℝ)
    (hl : Lines T) (hcard : ∀ l ∈ T, (l.card : ℝ) = q) :
    (∑ p ∈ P, degree T p ^ 2) ≤ (T.card : ℝ) * q + (T.card : ℝ) ^ 2 := by
  classical
  calc
    _ = ∑ l ∈ T, ∑ k ∈ T, ((P.filter fun p => p ∈ l ∧ p ∈ k).card : ℝ) := by
      simp only [degree, ← sum_boole, sq, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun l _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun k _ => sum_congr rfl fun p _ => ?_
      by_cases hpl : p ∈ l <;> by_cases hpk : p ∈ k <;> simp [hpl, hpk]
    _ ≤ ∑ l ∈ T, ∑ k ∈ T, ((if k = l then q else 0) + 1) := by
      refine sum_le_sum fun l hlT => sum_le_sum fun k hkT => ?_
      by_cases hkl : k = l
      · subst k
        simp only [if_pos rfl]
        have hsub : (P.filter fun p => p ∈ l ∧ p ∈ l) ⊆ l :=
          fun _ hp => (mem_filter.mp hp).2.1
        rw [← hcard l hlT]
        exact (Nat.cast_le.mpr (card_le_card hsub)).trans (le_add_of_nonneg_right zero_le_one)
      · simp only [if_neg hkl, zero_add]
        have hle : (P.filter fun p => p ∈ l ∧ p ∈ k).card ≤ 1 := by
          refine card_le_one.mpr fun x hx y hy => ?_
          by_contra hxy
          have hx' := (mem_filter.mp hx).2
          have hy' := (mem_filter.mp hy).2
          exact hkl (line_eq k l x y (hl k hkT) (hl l hlT) hxy
            hx'.2 hy'.2 hx'.1 hy'.1)
        exact_mod_cast hle
    _ = _ := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
      have hdiag : (∑ l ∈ T, ∑ k ∈ T, if k = l then q else 0) = (T.card : ℝ) * q := by
        calc
          _ = ∑ _l ∈ T, q := sum_congr rfl fun l hlT => by simp [hlT]
          _ = _ := by simp
      rw [hdiag]
      ring

/-- A surface with few contained lines and at most two points on every other line
has few contained lines from the rich core. -/
private theorem surface_bound (n D : ℝ) (M : Family F) (S : Finset (Point F))
    (hs : Scale F n D) (hc : Core M n D)
    (hcut : ∀ l ∈ M, ¬ l ⊆ S → (l ∩ S).card ≤ 2)
    (hcontained : ((M.filter fun l => l ⊆ S).card : ℝ) ≤ 4 * D * n ^ 2) :
    ((M.filter fun l => l ⊆ S).card : ℝ) ≤ n * D ^ 13 := by
  classical
  have hD : 0 < D := by linarith [hs.loss]
  have hD1 : 1 ≤ D := by linarith [hs.loss]
  have hn : 0 < n := lt_of_lt_of_le (by positivity) hs.room
  let T := M.filter fun l => l ⊆ S
  let t : ℝ := T.card
  let P := S.filter fun p => n / D ^ 3 ≤ degree M p
  have hT : T ⊆ M := filter_subset _ _
  have hline (l : Line F) (hlM : l ∈ M) : (l.card : ℝ) = n ^ 2 := by
    rw [line_card l (hc.lines l hlM), hs.size]
  have hIt : t * (n ^ 2 / D ^ 3) ≤ ∑ p ∈ P, degree T p := by
    rw [sum_degree]
    calc
      _ = ∑ _l ∈ T, n ^ 2 / D ^ 3 := by simp [t]
      _ ≤ _ := by
        refine sum_le_sum fun l hlT => ?_
        have heq : (P.filter fun p => p ∈ l) =
            l.filter fun p => n / D ^ 3 ≤ degree M p := by
          ext p
          simp only [P, mem_filter]
          constructor
          · exact fun ⟨⟨_, hp⟩, hpl⟩ => ⟨hpl, hp⟩
          · exact fun ⟨hpl, hp⟩ => ⟨⟨(mem_filter.mp hlT).2 hpl, hp⟩, hpl⟩
        rw [heq]
        exact hc.rich l (hT hlT)
  have hIS : (∑ p ∈ S, degree M p) ≤ 6 * D * n ^ 4 := by
    rw [sum_degree]
    calc
      _ ≤ ∑ l ∈ M, ((if l ⊆ S then n ^ 2 else 0) + 2) := by
        refine sum_le_sum fun l hlM => ?_
        by_cases hls : l ⊆ S
        · simp only [if_pos hls]
          rw [← hline l hlM]
          exact (Nat.cast_le.mpr (card_le_card (fun _ hp => (mem_filter.mp hp).2))).trans
            (le_add_of_nonneg_right (by norm_num))
        · simp only [if_neg hls, zero_add]
          have heq : (S.filter fun p => p ∈ l) = l ∩ S := by
            ext p
            simp [and_comm]
          rw [heq]
          exact_mod_cast hcut l hlM hls
      _ = t * n ^ 2 + (M.card : ℝ) * 2 := by
        rw [sum_add_distrib, ← sum_filter]
        simp [t, T]
      _ ≤ (4 * D * n ^ 2) * n ^ 2 + (D * n ^ 4) * 2 :=
        add_le_add (mul_le_mul_of_nonneg_right hcontained (sq_nonneg n))
          (mul_le_mul_of_nonneg_right hc.size (by norm_num))
      _ = _ := by ring
  have hX : (P.card : ℝ) ≤ 6 * D ^ 4 * n ^ 3 := by
    have hsum : (P.card : ℝ) * (n / D ^ 3) ≤ 6 * D * n ^ 4 := by
      calc
        _ = ∑ _p ∈ P, n / D ^ 3 := by simp
        _ ≤ ∑ p ∈ P, degree M p :=
          sum_le_sum fun p hp => (mem_filter.mp hp).2
        _ ≤ ∑ p ∈ S, degree M p :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => by
            unfold degree
            positivity
        _ ≤ _ := hIS
    calc
      _ ≤ (6 * D * n ^ 4) / (n / D ^ 3) := (le_div_iff₀ (by positivity)).mpr hsum
      _ = _ := by field_simp; ring
  have hmoment : (∑ p ∈ P, degree T p ^ 2) ≤ t * n ^ 2 + t ^ 2 :=
    degree_square_sum T P (n ^ 2) (fun l hlT => hc.lines l (hT hlT))
      (fun l hlT => hline l (hT hlT))
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  by_cases ht : t = 0
  · change t ≤ _
    rw [ht]
    positivity
  have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
  have hsharp : t ≤ 30 * n * D ^ 11 := by
    refine le_of_mul_le_mul_left (a := t * n ^ 4 / D ^ 6) ?_ (by positivity)
    calc
      _ = (t * (n ^ 2 / D ^ 3)) ^ 2 := by field_simp; ring
      _ ≤ (∑ p ∈ P, degree T p) ^ 2 := pow_le_pow_left₀ (by positivity) hIt 2
      _ ≤ (P.card : ℝ) * ∑ p ∈ P, degree T p ^ 2 := by
        simpa using sum_mul_sq_le_sq_mul_sq P (fun _ => (1 : ℝ)) (degree T)
      _ ≤ (6 * D ^ 4 * n ^ 3) * (t * n ^ 2 + t ^ 2) :=
        mul_le_mul hX hmoment (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ ≤ (6 * D ^ 4 * n ^ 3) * (5 * D * (t * n ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc
          _ = t * n ^ 2 + t * t := by ring
          _ ≤ t * n ^ 2 + t * (4 * D * n ^ 2) :=
            add_le_add_left (mul_le_mul_of_nonneg_left hcontained ht0) _
          _ = (1 + 4 * D) * (t * n ^ 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hD1]) (by positivity)
      _ = _ := by field_simp; ring
  have habsorb : (30 : ℝ) ≤ D ^ 2 :=
    (by norm_num : (30 : ℝ) ≤ 64 ^ 2).trans (pow_le_pow_left₀ (by norm_num) hs.loss 2)
  change t ≤ _
  calc
    _ ≤ 30 * n * D ^ 11 := hsharp
    _ = 30 * (n * D ^ 11) := by ring
    _ ≤ D ^ 2 * (n * D ^ 11) := mul_le_mul_of_nonneg_right habsorb (by positivity)
    _ = _ := by ring

theorem nonconcentration :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (n D : ℝ) (M : Family F),
      Scale F n D → Core M n D →
      PlaneBound M (n * D ^ 13) ∧ TripleBound M (n * D ^ 13) := by
  intro F _ _ _ n D M hs hc
  classical
  have hD : 0 < D := by linarith [hs.loss]
  have hD1 : 1 ≤ D := by linarith [hs.loss]
  constructor
  · intro π hπ
    apply surface_bound n D M π hs hc
    · intro l hlM hnsub
      apply le_trans _ (by decide : 1 ≤ 2)
      refine card_le_one.mpr fun x hx y hy => ?_
      by_contra hxy
      exact hnsub (line_in_plane l π x y (hc.lines l hlM) hπ hxy
        (mem_inter.mp hx).1 (mem_inter.mp hy).1 (mem_inter.mp hx).2 (mem_inter.mp hy).2)
    · exact (hc.planes π hπ).trans (by
        calc
          D * n ^ 2 ≤ (4 * D) * n ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg n)
          _ = _ := rfl)
  · intro a b c ha hb hc' hab hac hbc U hUM hU
    have hDn : D ≤ n := by
      have hp : D ^ 1 ≤ D ^ 80 := pow_le_pow_right₀ hD1 (by norm_num)
      exact (by simpa only [pow_one] using hp : D ≤ D ^ 80).trans hs.room
    have hq : 3 ≤ Fintype.card F := by
      have hn3 : (3 : ℝ) ≤ n := by linarith [hs.loss]
      have h : (3 : ℝ) ≤ (Fintype.card F : ℝ) := by
        rw [hs.size]
        nlinarith only [hn3, sq_nonneg (n - 3)]
      exact_mod_cast h
    obtain ⟨S, hcover, hcut, hS⟩ := transversal_surface D M
      hq hD1 hc.lines (by simpa only [hs.size] using hc.planes)
      a b c ha hb hc' hab hac hbc
    have hsub : U ⊆ M.filter fun l => l ⊆ S := by
      intro l hlU
      have hlM := hUM hlU
      exact mem_filter.mpr ⟨hlM, hcover l (hc.lines l hlM) (hU l hlU).1 (hU l hlU).2⟩
    apply (Nat.cast_le.mpr (card_le_card hsub)).trans
    exact surface_bound n D M S hs hc (fun l hlM => hcut l (hc.lines l hlM))
      (by simpa only [hs.size] using hS)

end Impl.Applications.Wolff.Nonconcentration.Main
