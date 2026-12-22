import Mathlib.Data.Finset.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace Impl.Incidence.DenseGridPruning

private theorem card_filter_partition {γ : Type} (E : Finset γ)
    (P : γ → Prop) [DecidablePred P] :
    (E.card : ℝ) = ((E.filter P).card : ℝ) +
      ((E.filter fun e => ¬ P e).card : ℝ) := by
  exact_mod_cast (Finset.filter_card_add_filter_neg_card_eq_card (s := E) P).symm

/-- The budget charges a deleted vertex the original size of the opposite side.
The remaining budget guarantees a fixed lower bound on the number of edges. -/
private theorem prune_with_budget {α β : Type} [DecidableEq α] [DecidableEq β]
    (U : Finset α) (V : Finset β) (K : ℝ)
    (A : Finset α) (B : Finset β) (E : Finset (α × β))
    (hGrid : E ⊆ A ×ˢ B)
    (hBudget : 2 * (U.card : ℝ) * (V.card : ℝ) +
      (A.card : ℝ) * (V.card : ℝ) + (B.card : ℝ) * (U.card : ℝ) ≤
      (E.card : ℝ) * (4 * K)) :
    ∃ A₀ ⊆ A, ∃ B₀ ⊆ B, ∃ E₀ ⊆ E,
      E₀ ⊆ A₀ ×ˢ B₀ ∧
      (U.card : ℝ) * (V.card : ℝ) ≤ (E₀.card : ℝ) * (2 * K) ∧
      (∀ u ∈ A₀, (V.card : ℝ) ≤
        ((E₀.filter fun p => p.1 = u).card : ℝ) * (4 * K)) ∧
      (∀ v ∈ B₀, (U.card : ℝ) ≤
        ((E₀.filter fun p => p.2 = v).card : ℝ) * (4 * K)) := by
  by_cases hLeft : ∃ u ∈ A, ((E.filter fun p => p.1 = u).card : ℝ) * (4 * K) <
      (V.card : ℝ)
  · obtain ⟨u, hu, hDegree⟩ := hLeft
    let E' := E.filter fun p => p.1 ≠ u
    have hSub : E' ⊆ E := Finset.filter_subset _ _
    have hGrid' : E' ⊆ A.erase u ×ˢ B := by
      intro p hp
      obtain ⟨hpE, hpNe⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpA, hpB⟩ := Finset.mem_product.mp (hGrid hpE)
      exact Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hpNe, hpA⟩, hpB⟩
    have hCard : (A.card : ℝ) = ((A.erase u).card : ℝ) + 1 := by
      exact_mod_cast (Finset.card_erase_add_one hu).symm
    have hEdges : (E.card : ℝ) = ((E.filter fun p => p.1 = u).card : ℝ) +
        (E'.card : ℝ) := card_filter_partition E (fun p => p.1 = u)
    have hBudget' : 2 * (U.card : ℝ) * (V.card : ℝ) +
        ((A.erase u).card : ℝ) * (V.card : ℝ) + (B.card : ℝ) * (U.card : ℝ) ≤
        (E'.card : ℝ) * (4 * K) := by
      rw [hCard, hEdges] at hBudget
      linarith only [hBudget, hDegree]
    have hSmaller := Finset.card_erase_lt_of_mem hu
    obtain ⟨A₀, hA₀, B₀, hB₀, E₀, hE₀, hRest⟩ :=
      prune_with_budget U V K (A.erase u) B E' hGrid' hBudget'
    exact ⟨A₀, hA₀.trans (Finset.erase_subset _ _), B₀, hB₀, E₀,
      hE₀.trans hSub, hRest⟩
  by_cases hRight : ∃ v ∈ B, ((E.filter fun p => p.2 = v).card : ℝ) * (4 * K) <
      (U.card : ℝ)
  · obtain ⟨v, hv, hDegree⟩ := hRight
    let E' := E.filter fun p => p.2 ≠ v
    have hSub : E' ⊆ E := Finset.filter_subset _ _
    have hGrid' : E' ⊆ A ×ˢ B.erase v := by
      intro p hp
      obtain ⟨hpE, hpNe⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpA, hpB⟩ := Finset.mem_product.mp (hGrid hpE)
      exact Finset.mem_product.mpr ⟨hpA, Finset.mem_erase.mpr ⟨hpNe, hpB⟩⟩
    have hCard : (B.card : ℝ) = ((B.erase v).card : ℝ) + 1 := by
      exact_mod_cast (Finset.card_erase_add_one hv).symm
    have hEdges : (E.card : ℝ) = ((E.filter fun p => p.2 = v).card : ℝ) +
        (E'.card : ℝ) := card_filter_partition E (fun p => p.2 = v)
    have hBudget' : 2 * (U.card : ℝ) * (V.card : ℝ) +
        (A.card : ℝ) * (V.card : ℝ) + ((B.erase v).card : ℝ) * (U.card : ℝ) ≤
        (E'.card : ℝ) * (4 * K) := by
      rw [hCard, hEdges] at hBudget
      linarith only [hBudget, hDegree]
    have hSmaller := Finset.card_erase_lt_of_mem hv
    obtain ⟨A₀, hA₀, B₀, hB₀, E₀, hE₀, hRest⟩ :=
      prune_with_budget U V K A (B.erase v) E' hGrid' hBudget'
    exact ⟨A₀, hA₀, B₀, hB₀.trans (Finset.erase_subset _ _), E₀,
      hE₀.trans hSub, hRest⟩
  · refine ⟨A, Finset.Subset.rfl, B, Finset.Subset.rfl, E, Finset.Subset.rfl,
      hGrid, ?_, ?_, ?_⟩
    · have hA : 0 ≤ (A.card : ℝ) * (V.card : ℝ) := by positivity
      have hB : 0 ≤ (B.card : ℝ) * (U.card : ℝ) := by positivity
      linarith only [hBudget, hA, hB]
    · intro u hu
      exact le_of_not_gt fun h => hLeft ⟨u, hu, h⟩
    · intro v hv
      exact le_of_not_gt fun h => hRight ⟨v, hv, h⟩
termination_by A.card + B.card
decreasing_by all_goals omega

theorem prune_dense_grid {α β : Type} [DecidableEq α] [DecidableEq β]
    (U : Finset α) (V : Finset β) (G : Finset (α × β)) (K : ℝ)
    (hGrid : G ⊆ U ×ˢ V) (hU : U.Nonempty) (hV : V.Nonempty) (_hK : 1 ≤ K)
    (hDensity : (U.card : ℝ) * (V.card : ℝ) ≤ (G.card : ℝ) * K) :
    ∃ U₀ ⊆ U, ∃ V₀ ⊆ V, ∃ G₀ ⊆ G,
      U₀.Nonempty ∧ V₀.Nonempty ∧ G₀ ⊆ U₀ ×ˢ V₀ ∧
      (U.card : ℝ) * (V.card : ℝ) ≤ (G₀.card : ℝ) * (2 * K) ∧
      (∀ u ∈ U₀, (V₀.card : ℝ) ≤
        ((G₀.filter fun p => p.1 = u).card : ℝ) * (4 * K)) ∧
      (∀ v ∈ V₀, (U₀.card : ℝ) ≤
        ((G₀.filter fun p => p.2 = v).card : ℝ) * (4 * K)) := by
  have hBudget : 2 * (U.card : ℝ) * (V.card : ℝ) +
      (U.card : ℝ) * (V.card : ℝ) + (V.card : ℝ) * (U.card : ℝ) ≤
      (G.card : ℝ) * (4 * K) := by
    linarith only [hDensity]
  obtain ⟨U₀, hU₀, V₀, hV₀, G₀, hG₀, hGrid₀, hDensity₀, hLeft, hRight⟩ :=
    prune_with_budget U V K U V G hGrid hBudget
  have hUpos : (0 : ℝ) < U.card := by exact_mod_cast Finset.card_pos.mpr hU
  have hVpos : (0 : ℝ) < V.card := by exact_mod_cast Finset.card_pos.mpr hV
  have hEdge : G₀.Nonempty := by
    by_contra hEmpty
    have hEq : G₀ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hEmpty
    simp [hEq] at hDensity₀
    exact (not_le_of_gt (mul_pos hUpos hVpos)) hDensity₀
  obtain ⟨p, hp⟩ := hEdge
  obtain ⟨hpU, hpV⟩ := Finset.mem_product.mp (hGrid₀ hp)
  have hUle : (U₀.card : ℝ) ≤ (U.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hU₀
  have hVle : (V₀.card : ℝ) ≤ (V.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hV₀
  refine ⟨U₀, hU₀, V₀, hV₀, G₀, hG₀, ⟨p.1, hpU⟩, ⟨p.2, hpV⟩, hGrid₀,
    hDensity₀, ?_, ?_⟩
  · intro u hu
    exact hVle.trans (hLeft u hu)
  · intro v hv
    exact hUle.trans (hRight v hv)

end Impl.Incidence.DenseGridPruning
