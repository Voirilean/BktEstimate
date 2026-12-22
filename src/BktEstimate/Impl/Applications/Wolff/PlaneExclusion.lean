import BktEstimate.Specs.WolffGeometry
import BktEstimate.Impl.Applications.Wolff.AffineGeometry.Main

namespace Impl.Applications.Wolff.PlaneExclusion

open Specs.MainStatement Specs.WolffGeometry
open Impl.Applications.Wolff.AffineGeometry.Main (line_in_plane spanning_plane)
open Classical

/-- After (20), separated intersections exclude a common plane for the bases.
Trim only after using the full set of stems in this argument. -/
theorem skew_of_separated_stems :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (n D : ℝ) (M : Family F),
      Scale F n D → Lines M → PlaneBound M (n * D ^ 13) →
      ∀ a ∈ M, ∀ b ∈ M, ∀ U ⊆ M,
        n ^ 2 / D ^ 14 ≤ (U.card : ℝ) →
        (∀ s ∈ U, a ≠ b ∧ ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x ∈ a ∧ y ∈ b) →
        Skew a b ∧ ∃ T ⊆ U, (∀ s ∈ T, Joins a b s) ∧
          n ^ 2 / D ^ 14 ≤ (T.card : ℝ) ∧ T.card ≤ Fintype.card F := by
  intro F _ _ _ n D M hscale hlines hbound a ha b hb U hUM hsize hsep
  have hD : 1 < D := lt_of_lt_of_le (by norm_num) hscale.loss
  have hDpos : 0 < D := zero_lt_one.trans hD
  have hn : 0 < n := lt_of_lt_of_le (pow_pos hDpos 80) hscale.room
  have hgap : n * D ^ 13 < n ^ 2 / D ^ 14 := by
    have hsmall : D ^ 27 < n :=
      lt_of_lt_of_le (pow_lt_pow_right₀ hD (by decide : 27 < 80)) hscale.room
    apply (lt_div_iff₀ (pow_pos hDpos 14)).2
    rw [mul_assoc, ← pow_add, sq]
    exact mul_lt_mul_of_pos_left hsmall hn
  have hmany := hgap.trans_le hsize
  have hu : 0 < (U.card : ℝ) := (mul_pos hn (pow_pos hDpos 13)).trans hmany
  obtain ⟨s₀, hs₀⟩ := Finset.card_pos.mp (show 0 < U.card by exact_mod_cast hu)
  have hab := (hsep s₀ hs₀).1
  have hno : ¬ ∃ π : Line F, IsPlane3 π ∧ a ⊆ π ∧ b ⊆ π := by
    rintro ⟨π, hπ, haπ, hbπ⟩
    have sub : U ⊆ M.filter (fun l => l ⊆ π) := by
      intro s hs
      obtain ⟨_, x, hxs, y, hys, hxy, hxa, hyb⟩ := hsep s hs
      exact Finset.mem_filter.mpr ⟨hUM hs, line_in_plane s π x y
        (hlines s (hUM hs)) hπ hxy hxs hys (haπ hxa) (hbπ hyb)⟩
    exact (not_le_of_gt hmany) (le_trans (Nat.cast_le.mpr (Finset.card_le_card sub)) (hbound π hπ))
  have hdisj : Disjoint a b := by
    apply Finset.disjoint_left.mpr
    intro x hxa hxb
    exact hno (spanning_plane a b (hlines a ha) (hlines b hb)
      hab ⟨x, hxa, hxb⟩)
  obtain ⟨T, hTU, hcard⟩ := Finset.exists_subset_card_eq
    (show min U.card (Fintype.card F) ≤ U.card from min_le_left _ _)
  refine ⟨⟨hdisj, hno⟩, T, hTU, ?_, ?_, hcard.le.trans (min_le_right _ _)⟩
  · intro s hs
    obtain ⟨_, x, hxs, y, hys, _, hxa, hyb⟩ := hsep s (hTU hs)
    exact ⟨⟨x, hxs, hxa⟩, ⟨y, hys, hyb⟩⟩
  · rw [hcard]
    rcases le_total U.card (Fintype.card F) with h | h
    · rw [min_eq_left h]
      exact hsize
    · rw [min_eq_right h, hscale.size]
      exact div_le_self (sq_nonneg n) (one_le_pow₀ hD.le)

end Impl.Applications.Wolff.PlaneExclusion
