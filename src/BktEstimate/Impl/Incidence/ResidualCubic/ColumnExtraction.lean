import BktEstimate.Specs.MainStatement
import BktEstimate.Impl.Incidence.HorizontalProductWitnesses
import Mathlib.Tactic

namespace Impl.Incidence.ResidualCubic.ColumnExtraction

open Finset
open Specs.MainStatement (prodset)

/-- Contract of card L02: from a row-regular incidence grid `G ⊆ U × V` with
row degrees at least `|V| / (2K)`, extract a nonempty set of popular columns
`W ⊆ V` of size at least `|V| / (4K)` whose product set is controlled by the
label set `S = G.image (·.1 * ·.2)` and `U · U`. -/
def Statement : Prop :=
  ∀ {α : Type} [CommGroup α] [DecidableEq α]
    (U V : Finset α) (G : Finset (α × α)) (K : ℝ),
    G ⊆ U ×ˢ V →
    U.Nonempty →
    V.Nonempty →
    1 ≤ K →
    (∀ u ∈ U, (V.card : ℝ) ≤ ((G.filter fun p => p.1 = u).card : ℝ) * (2 * K)) →
    ∃ W ⊆ V, W.Nonempty ∧
      (V.card : ℝ) ≤ (4 * K) * (W.card : ℝ) ∧
      ((prodset W W).card : ℝ) * (U.card : ℝ) ^ 2 ≤
        16 * K ^ 2 * ((G.image fun p => p.1 * p.2).card : ℝ) ^ 2 *
          ((prodset U U).card : ℝ)

theorem column_extraction : Statement := by
  intro α _ _ U V G K hGV hU hV hK hRows₀
  let S : Finset α := G.image fun p => p.1 * p.2
  have hRows : ∀ a ∈ U, (V.card : ℝ) ≤
      ((V.filter fun w => a * w ∈ S).card : ℝ) * (2 * K) := by
    intro a haU
    have hdeg := hRows₀ a haU
    have hcard : (G.filter fun p => p.1 = a).card ≤
        (V.filter fun w => a * w ∈ S).card := by
      classical
      apply card_le_card_of_injOn (fun p : α × α => p.2)
      · intro p hp
        rw [mem_filter] at hp ⊢
        rcases hp with ⟨hpG, hpa⟩
        have hpUV : p ∈ U ×ˢ V := hGV hpG
        rw [mem_product] at hpUV
        refine ⟨hpUV.2, ?_⟩
        rw [mem_image]
        exact ⟨p, hpG, by rw [hpa]⟩
      · intro p hp q hq heq
        have hp' : p ∈ G ∧ p.1 = a := by
          simpa only [Finset.mem_coe, mem_filter] using hp
        have hq' : q ∈ G ∧ q.1 = a := by
          simpa only [Finset.mem_coe, mem_filter] using hq
        exact Prod.ext (hp'.2.trans hq'.2.symm) heq
    refine hdeg.trans ?_
    apply mul_le_mul_of_nonneg_right ?_ (by linarith : 0 ≤ 2 * K)
    exact_mod_cast hcard
  obtain ⟨W, hWV, hWne, hSize, hProd⟩ :=
    Impl.Incidence.HorizontalProductWitnesses.popular_columns_product_bound
      U V S K hU hV hK hRows
  refine ⟨W, hWV, hWne, hSize, ?_⟩
  simpa [S] using hProd

end Impl.Incidence.ResidualCubic.ColumnExtraction
