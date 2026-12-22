import BktEstimate.Specs.WolffGeometry
import BktEstimate.Impl.Applications.Wolff.SkewStems.Main
import BktEstimate.Impl.Applications.Wolff.Hairbrush.Main
import BktEstimate.Impl.Applications.Wolff.BrushPopularity.PivotMoment
import BktEstimate.Impl.Applications.Wolff.BrushPopularity.DisjointStems
import BktEstimate.Impl.Applications.Wolff.BrushPopularity.PopularBristles

namespace Impl.Applications.Wolff.BrushPopularity.Main

open Specs.MainStatement Specs.WolffGeometry
open Impl.Applications.Wolff.SkewStems.Main (skew_stems)
open Impl.Applications.Wolff.Hairbrush.Main (brush_sizes shared_endpoint_bound)
open Impl.Applications.Wolff.BrushPopularity.PivotMoment (exists_pivot)
open Impl.Applications.Wolff.BrushPopularity.DisjointStems (retain_disjoint_stems)
open Impl.Applications.Wolff.BrushPopularity.PopularBristles (popular_bristles)

theorem popular_chart {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (n D : ℝ) (M : Family F) (scale : Scale F n D) (core : Core M n D)
    (planeBound : PlaneBound M (n * D ^ 13))
    (tripleBound : TripleBound M (n * D ^ 13))
    (P : Finset (Point F)) (pointBound : (P.card : ℝ) ≤ D * n ^ 5)
    (covered : ∀ l ∈ M, l ⊆ P) :
    ∃ (a b s : Line F) (S H : Family F),
      IsLine3 a ∧ IsLine3 b ∧ IsLine3 s ∧ Skew a b ∧ Joins a b s ∧
      Chart a b s S H ∧ TripleBound H (n * D ^ 13) ∧
      S.card ≤ Fintype.card F ∧ n ^ 3 / D ^ 44 ≤ (H.card : ℝ) ∧
      ∀ h ∈ H, n / D ^ 34 ≤ ((hits S h).card : ℝ) := by
  classical
  obtain ⟨a, ha, b, hb, T, hTM, hab, hTJoins, hTCard, hTCap⟩ :=
    skew_stems n D M scale core planeBound
  have brushSize (t : Line F) (ht : t ∈ T) :=
    brush_sizes n D M scale core P pointBound covered
      a ha b hb hab t (hTM ht) (hTJoins t ht)
  obtain ⟨s, hs, pivotCount⟩ :=
    exists_pivot n D M T a b scale core.size hTCard
      (fun t ht => (brushSize t ht).1)
  have badCount :=
    shared_endpoint_bound M T (n * D ^ 13)
      core.lines planeBound hTM a ha b hb hab hTJoins s hs
  obtain ⟨S, hST, disjointPivot, retainedCount⟩ :=
    retain_disjoint_stems n D M T a b s scale
      (brushSize s hs).2 badCount pivotCount
  have haLine := core.lines a ha
  have hbLine := core.lines b hb
  have hSM : S ⊆ M := fun _ ht => hTM (hST ht)
  have hSJoins : ∀ t ∈ S, Joins a b t := fun t ht => hTJoins t (hST ht)
  obtain ⟨H, hHBrush, hHCard, hHits⟩ :=
    popular_bristles n D M S a b s scale core.lines tripleBound
      haLine hbLine hab.1 hSM hSJoins (brushSize s hs).2 retainedCount
  have brushConditions (h : Line F) (hh : h ∈ H) :
      h ∈ M ∧ Meets h s ∧ Disjoint h a ∧ Disjoint h b := by
    simpa only [brush, Finset.mem_filter] using hHBrush hh
  have hHM : H ⊆ M := fun h hh => (brushConditions h hh).1
  have chart : Chart a b s S H := {
    left := fun t ht => core.lines t (hSM ht)
    right := fun h hh => core.lines h (hHM hh)
    stems := fun t ht => ⟨hSJoins t ht, disjointPivot t ht⟩
    bristles := fun h hh => (brushConditions h hh).2
    witnesses := fun h hh => (hHits h hh).2 }
  have hHTriple : TripleBound H (n * D ^ 13) := by
    intro x y z hx hy hz hxy hxz hyz U hUH hU
    exact tripleBound x y z hx hy hz hxy hxz hyz U (fun h hh => hHM (hUH hh)) hU
  exact ⟨a, b, s, S, H, haLine, hbLine, core.lines s (hTM hs), hab, hTJoins s hs,
    chart, hHTriple, (Finset.card_le_card hST).trans hTCap, hHCard,
    fun h hh => (hHits h hh).1⟩

end Impl.Applications.Wolff.BrushPopularity.Main
