import BktEstimate.Specs.WolffGeometry
import BktEstimate.Impl.Applications.Wolff.AffineGeometry.Main
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace Impl.Applications.Wolff.Hairbrush.OffStemIncidences

open Specs.MainStatement Specs.WolffGeometry Finset
open Impl.Applications.Wolff.AffineGeometry.Main (line_card line_eq line_in_plane spanning_plane)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- All but the unique point of intersection remain after deleting the stem. -/
private theorem off_card (l s : Line F) (hl : IsLine3 l) (hs : IsLine3 s)
    (hne : l ≠ s) (hmeet : Meets l s) :
    ((l \ s).card : ℝ) = (Fintype.card F : ℝ) - 1 := by
  obtain ⟨x, hxl, hxs⟩ := hmeet
  have he : l \ s = l.erase x := by
    ext y
    rw [mem_sdiff, mem_erase]
    constructor
    · exact fun h => ⟨fun hxy => h.2 (hxy.symm ▸ hxs), h.1⟩
    · exact fun h => ⟨h.2, fun hys =>
        hne (line_eq l s y x hl hs h.1 h.2 hxl hys hxs)⟩
  rw [he, eq_sub_iff_add_eq, ← line_card l hl]
  exact_mod_cast card_erase_add_one hxl

omit [Field F] [Fintype F] in
/-- Weighting each incidence by a function of its point gives both moment identities. -/
private theorem weighted_count (s : Line F) (H : Family F) (P : Finset (Point F))
    (hP : ∀ l ∈ H, l ⊆ P) (f : Point F → ℝ) :
    (∑ x ∈ P, ((H.filter fun k => x ∈ k \ s).card : ℝ) * f x) =
      ∑ l ∈ H, ∑ x ∈ l \ s, f x := by
  simp only [← sum_boole, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun l hl => ?_
  have he : (P.filter fun x => x ∈ l \ s) = l \ s := by
    ext x
    exact mem_filter.trans (and_iff_right_of_imp fun h => hP l hl (mem_sdiff.mp h).1)
  simp only [ite_mul, one_mul, zero_mul, ← sum_filter, he]

/-- The diagonal contributes q−1. Every off-diagonal intersection is unique
and forces the other line into the plane of the chosen line and the stem. -/
private theorem row_bound (s : Line F) (H : Family F) (B : ℝ)
    (hs : IsLine3 s) (hH : Lines H) (hB : PlaneBound H B)
    (hm : ∀ k ∈ H, k ≠ s ∧ Meets k s) (l : Line F) (hl : l ∈ H) :
    (∑ x ∈ l \ s, ((H.filter fun k => x ∈ k \ s).card : ℝ)) ≤
      (Fintype.card F : ℝ) - 1 + B := by
  obtain ⟨hne, hmeet⟩ := hm l hl
  obtain ⟨π, hπ, hlπ, hsπ⟩ := spanning_plane l s (hH l hl) hs hne hmeet
  let C (k : Line F) := (l \ s).filter fun x => x ∈ k \ s
  have hdiag : C l = l \ s := by ext x; simp [C]
  calc
    _ = ∑ k ∈ H, ((C k).card : ℝ) := by
      simp only [C, ← sum_boole]
      exact sum_comm
    _ = (Fintype.card F : ℝ) - 1 + ∑ k ∈ H.erase l, ((C k).card : ℝ) := by
      rw [← add_sum_erase H (fun k => ((C k).card : ℝ)) hl, hdiag,
        off_card l s (hH l hl) hs hne hmeet]
    _ ≤ (Fintype.card F : ℝ) - 1 +
        ∑ k ∈ H.erase l, if k ⊆ π then (1 : ℝ) else 0 := by
      apply add_le_add_left
      refine sum_le_sum fun k hk => ?_
      obtain ⟨hkl, hkH⟩ := mem_erase.mp hk
      have hpt (x : Point F) (hx : x ∈ C k) : (x ∈ l ∧ x ∉ s) ∧ x ∈ k := by
        obtain ⟨hxl, hxk⟩ := mem_filter.mp hx
        exact ⟨mem_sdiff.mp hxl, (mem_sdiff.mp hxk).1⟩
      by_cases hsub : k ⊆ π
      · rw [if_pos hsub]
        have hc : (C k).card ≤ 1 := by
          refine card_le_one.mpr fun x hx y hy => ?_
          by_contra hxy
          exact hkl (line_eq k l x y (hH k hkH) (hH l hl) hxy
            (hpt x hx).2 (hpt y hy).2 (hpt x hx).1.1 (hpt y hy).1.1)
        exact_mod_cast hc
      · have hempty : C k = ∅ := by
          apply eq_empty_of_forall_not_mem
          intro x hx
          obtain ⟨⟨hxl, hxs⟩, hxk⟩ := hpt x hx
          obtain ⟨y, hyk, hys⟩ := (hm k hkH).2
          exact hsub (line_in_plane k π x y (hH k hkH) hπ
            (fun he => hxs (he.symm ▸ hys)) hxk hyk (hlπ hxl) (hsπ hys))
        simp [hsub, hempty]
    _ ≤ _ := by
      rw [sum_boole]
      apply add_le_add_left
      refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hB π hπ)
      intro k hk
      obtain ⟨hkl, hsub⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨(mem_erase.mp hkl).2, hsub⟩

theorem off_stem_bound :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (s : Line F) (H : Family F)
      (P : Finset (Point F)) (B : ℝ),
      IsLine3 s → Lines H → PlaneBound H B → 0 ≤ B →
      (∀ l ∈ H, l ≠ s ∧ Meets l s ∧ l ⊆ P) →
        (H.card : ℝ) * ((Fintype.card F : ℝ) - 1) ^ 2 ≤
          (P.card : ℝ) * ((Fintype.card F : ℝ) - 1 + B) := by
  intro F _ _ _ s H P B hs hH hB hB0 hm
  rcases H.eq_empty_or_nonempty with he | hne
  · have hq : (1 : ℝ) ≤ Fintype.card F := by
      exact_mod_cast (show 1 ≤ Fintype.card F from Fintype.card_pos)
    rw [he, card_empty, Nat.cast_zero, zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (sub_nonneg.mpr hq) hB0)
  have hpos : 0 < (H.card : ℝ) := by exact_mod_cast card_pos.mpr hne
  let d (x : Point F) := ((H.filter fun k => x ∈ k \ s).card : ℝ)
  have hP : ∀ l ∈ H, l ⊆ P := fun l hl => (hm l hl).2.2
  have hmeet : ∀ l ∈ H, l ≠ s ∧ Meets l s := fun l hl => ⟨(hm l hl).1, (hm l hl).2.1⟩
  have hfirst : (∑ x ∈ P, d x) = (H.card : ℝ) * ((Fintype.card F : ℝ) - 1) := by
    calc
      _ = ∑ l ∈ H, ((l \ s).card : ℝ) := by
        simpa [d] using weighted_count s H P hP (fun _ => 1)
      _ = ∑ _l ∈ H, ((Fintype.card F : ℝ) - 1) :=
        sum_congr rfl fun l hl => off_card l s (hH l hl) hs (hmeet l hl).1 (hmeet l hl).2
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hsecond : (∑ x ∈ P, d x ^ 2) ≤
      (H.card : ℝ) * ((Fintype.card F : ℝ) - 1 + B) := by
    calc
      _ = ∑ l ∈ H, ∑ x ∈ l \ s, d x := by
        simpa only [sq, d] using weighted_count s H P hP d
      _ ≤ ∑ _l ∈ H, ((Fintype.card F : ℝ) - 1 + B) :=
        sum_le_sum (row_bound s H B hs hH hB hmeet)
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  refine le_of_mul_le_mul_left ?_ hpos
  calc
    _ = (∑ x ∈ P, d x) ^ 2 := by rw [hfirst]; ring
    _ ≤ (P.card : ℝ) * ∑ x ∈ P, d x ^ 2 := by
      simpa using sum_mul_sq_le_sq_mul_sq P (fun _ => (1 : ℝ)) d
    _ ≤ (P.card : ℝ) * ((H.card : ℝ) * ((Fintype.card F : ℝ) - 1 + B)) :=
      mul_le_mul_of_nonneg_left hsecond (Nat.cast_nonneg _)
    _ = _ := by ring

end Impl.Applications.Wolff.Hairbrush.OffStemIncidences
