import BktEstimate.Specs.WolffRegulus
import BktEstimate.Impl.Applications.Wolff.AffineGeometry.Main
import BktEstimate.Impl.Applications.Wolff.Regulus.AdaptedFrame.Main
import BktEstimate.Impl.Applications.Wolff.Regulus.QuadraticSections.Main
import BktEstimate.Impl.Applications.Wolff.Regulus.RulingClassification.Main
import BktEstimate.Impl.Applications.Wolff.Regulus.RulingCount.Main
import Mathlib.Tactic.Linarith

namespace Impl.Applications.Wolff.TransversalSurface.Main

open Specs.MainStatement Specs.WolffGeometry Specs.WolffRegulus
open Impl.Applications.Wolff.AffineGeometry.Main (line_in_plane)
open Impl.Applications.Wolff.Regulus.AdaptedFrame.Main (adapted_frame)
open Impl.Applications.Wolff.Regulus.QuadraticSections.Main (regulus_secants regulus_transversals)
open Impl.Applications.Wolff.Regulus.RulingClassification.Main (line_in_ruling)
open Impl.Applications.Wolff.Regulus.RulingCount.Main (ruling_count)
open Classical

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- A transversal of two disjoint lines in a plane has two distinct points there. -/
private lemma join_in_plane {u v π l : Line F} (hd : Disjoint u v)
    (hπ : IsPlane3 π) (hu : u ⊆ π) (hv : v ⊆ π) (hl : IsLine3 l) (hj : Joins u v l) :
    l ⊆ π := by
  obtain ⟨⟨x, hxl, hxu⟩, ⟨y, hyl, hyv⟩⟩ := hj
  have hxy : x ≠ y := fun e => Finset.disjoint_left.mp hd hxu (e.symm ▸ hyv)
  exact line_in_plane l π x y hl hπ hxy hxl hyl (hu hxu) (hv hyv)

/-- In the first case of Lemma 8.2 one plane already contains every transversal. -/
private lemma plane_or_skew (a b c : Line F) (hab : Disjoint a b) (hac : Disjoint a c)
    (hbc : Disjoint b c) :
    (∃ π : Line F, IsPlane3 π ∧
      ∀ l : Line F, IsLine3 l → Joins a b l → Meets l c → l ⊆ π) ∨
    (Skew a b ∧ Skew a c ∧ Skew b c) := by
  by_cases ab : ∃ π : Line F, IsPlane3 π ∧ a ⊆ π ∧ b ⊆ π
  · obtain ⟨π, hπ, ha, hb⟩ := ab
    exact Or.inl ⟨π, hπ, fun _ hl hj _ => join_in_plane hab hπ ha hb hl hj⟩
  by_cases ac : ∃ π : Line F, IsPlane3 π ∧ a ⊆ π ∧ c ⊆ π
  · obtain ⟨π, hπ, ha, hc⟩ := ac
    exact Or.inl ⟨π, hπ, fun _ hl hj hm => join_in_plane hac hπ ha hc hl ⟨hj.1, hm⟩⟩
  by_cases bc : ∃ π : Line F, IsPlane3 π ∧ b ⊆ π ∧ c ⊆ π
  · obtain ⟨π, hπ, hb, hc⟩ := bc
    exact Or.inl ⟨π, hπ, fun _ hl hj hm => join_in_plane hbc hπ hb hc hl ⟨hj.2, hm⟩⟩
  exact Or.inr ⟨⟨hab, ab⟩, ⟨hac, ac⟩, ⟨hbc, bc⟩⟩

/-- Geometry of BKT Lemma 8.2. The test lines need not belong to the family. -/
theorem transversal_surface (K : ℝ) (M : Family F) (hq : 3 ≤ Fintype.card F) (hK : 1 ≤ K)
    (hM : Lines M) (hp : PlaneBound M (K * (Fintype.card F : ℝ)))
    (a b c : Line F) (ha : IsLine3 a) (hb : IsLine3 b) (hc : IsLine3 c)
    (hab : Disjoint a b) (hac : Disjoint a c) (hbc : Disjoint b c) :
    ∃ S : Finset (Point F),
      (∀ l : Line F, IsLine3 l → Joins a b l → Meets l c → l ⊆ S) ∧
      (∀ l : Line F, IsLine3 l → ¬ l ⊆ S → (l ∩ S).card ≤ 2) ∧
      ((M.filter fun l => l ⊆ S).card : ℝ) ≤ 4 * K * (Fintype.card F : ℝ) := by
  have hq' : (3 : ℝ) ≤ Fintype.card F := by exact_mod_cast hq
  have hmul := mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg (α := ℝ) (Fintype.card F))
  rcases plane_or_skew a b c hab hac hbc with ⟨π, hπ, ht⟩ | ⟨sab, sac, sbc⟩
  · refine ⟨π, ht, ?_, (hp π hπ).trans ?_⟩
    · intro l hl hn
      by_contra! h
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (lt_trans (by decide : 1 < 2) h)
      obtain ⟨hxl, hxπ⟩ := Finset.mem_inter.mp hx
      obtain ⟨hyl, hyπ⟩ := Finset.mem_inter.mp hy
      exact hn (line_in_plane l π x y hl hπ hxy hxl hyl hxπ hyπ)
    · linarith
  · obtain ⟨E, he⟩ := adapted_frame a b c ha hb hc sab sac sbc
    refine ⟨regulus E, regulus_transversals E a b c he hab hac hbc,
      regulus_secants E, ?_⟩
    let U := M.filter fun l => l ⊆ regulus E
    have hu : Lines U := fun l hl => hM l (Finset.mem_filter.mp hl).1
    have hcount := ruling_count E U hu (fun l hl =>
      line_in_ruling E l hq (hu l hl) (Finset.mem_filter.mp hl).2)
    have hreal : (U.card : ℝ) ≤ 2 * ((Fintype.card F : ℝ) + 1) := by exact_mod_cast hcount
    exact hreal.trans (by linarith)

end Impl.Applications.Wolff.TransversalSurface.Main
