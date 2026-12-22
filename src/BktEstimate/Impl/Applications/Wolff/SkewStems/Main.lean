import BktEstimate.Specs.WolffGeometry
import BktEstimate.Impl.Applications.Wolff.SeparatedIntersections
import BktEstimate.Impl.Applications.Wolff.PlaneExclusion
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Impl.Applications.Wolff.SkewStems.Main

open Specs.MainStatement Specs.WolffGeometry
open Impl.Applications.Wolff.SeparatedIntersections (many_separated_pairs)
open Impl.Applications.Wolff.PlaneExclusion (skew_of_separated_stems)
open Classical

/-- The core size converts the lower bound per stem into one per base pair. -/
private theorem scale_estimate {m n D : ℝ} (hD : 64 ≤ D) (hm : m ≤ D * n ^ 4) :
    m * (n ^ 2 / D ^ 14) ≤ n ^ 6 / (8 * D ^ 12) := by
  have hd : 0 < D := by linarith
  calc
    _ ≤ D * n ^ 4 * (n ^ 2 / D ^ 14) := mul_le_mul_of_nonneg_right hm (by positivity)
    _ = n ^ 6 / D ^ 13 := by field_simp; ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      rw [pow_succ D 12, mul_comm (D ^ 12)]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private theorem indicator_sum {α : Type} (A : Finset α) (P : α → Prop) [DecidablePred P] :
    ((A.filter P).card : ℝ) = ∑ x ∈ A, if P x then (1 : ℝ) else 0 := by
  calc
    _ = ∑ _x ∈ A.filter P, (1 : ℝ) := by simp
    _ = _ := by rw [Finset.sum_filter]

theorem skew_stems :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (n D : ℝ) (M : Family F),
      Scale F n D → Core M n D →
      PlaneBound M (n * D ^ 13) →
      ∃ a ∈ M, ∃ b ∈ M, ∃ T ⊆ M,
        Skew a b ∧ (∀ s ∈ T, Joins a b s) ∧
        n ^ 2 / D ^ 14 ≤ (T.card : ℝ) ∧ T.card ≤ Fintype.card F := by
  intro F _ _ _ n D M hscale hcore hplane
  let good := fun (s : Line F) (ab : Line F × Line F) =>
    ab.1 ≠ ab.2 ∧ ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x ∈ ab.1 ∧ y ∈ ab.2
  let stems := fun ab => M.filter fun s => good s ab
  let R := M ×ˢ M
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image R
    (fun ab => ((stems ab).card : ℝ)) (hcore.nonempty.product hcore.nonempty)
  -- Count triples first by their stem and then by the ordered pair of bases.
  have hcount : (M.card : ℝ) * (n ^ 6 / (8 * D ^ 12)) ≤
      M.card * ((M.card : ℝ) * (stems p).card) := by
    calc
      _ = ∑ _s ∈ M, n ^ 6 / (8 * D ^ 12) := by simp
      _ ≤ ∑ s ∈ M, ((R.filter (good s)).card : ℝ) :=
        Finset.sum_le_sum (many_separated_pairs n D M hscale hcore)
      _ = ∑ s ∈ M, ∑ ab ∈ R, if good s ab then (1 : ℝ) else 0 := by
        exact Finset.sum_congr rfl fun s _ => indicator_sum R (good s)
      _ = ∑ ab ∈ R, ∑ s ∈ M, if good s ab then (1 : ℝ) else 0 := Finset.sum_comm
      _ = ∑ ab ∈ R, ((stems ab).card : ℝ) :=
        Finset.sum_congr rfl fun ab _ => (indicator_sum M (fun s => good s ab)).symm
      _ ≤ ∑ _ab ∈ R, ((stems p).card : ℝ) := Finset.sum_le_sum hmax
      _ = _ := by simp [R, Finset.card_product, mul_assoc]
  have hm : (0 : ℝ) < M.card := by exact_mod_cast Finset.card_pos.mpr hcore.nonempty
  have hstems : n ^ 2 / D ^ 14 ≤ ((stems p).card : ℝ) :=
    le_of_mul_le_mul_left
      ((scale_estimate hscale.loss hcore.size).trans (le_of_mul_le_mul_left hcount hm)) hm
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
  have hsub : stems p ⊆ M := Finset.filter_subset _ _
  obtain ⟨hskew, T, hT, hjoin, hlo, hhi⟩ :=
    skew_of_separated_stems n D M hscale hcore.lines hplane
      p.1 ha p.2 hb (stems p) hsub hstems (fun _ hs => (Finset.mem_filter.mp hs).2)
  exact ⟨p.1, ha, p.2, hb, T, hT.trans hsub, hskew, hjoin, hlo, hhi⟩

end Impl.Applications.Wolff.SkewStems.Main
