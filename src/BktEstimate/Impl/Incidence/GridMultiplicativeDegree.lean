import BktEstimate.Specs.MainStatement
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod

/-!
# Degree sums on a multiplicative grid

For a graph `G ⊆ U ×ˢ V` in a group whose edge labels `p.1 * p.2` lie in `S`,
the maps `p ↦ (p.1, p.1 * p.2)` and `p ↦ (p.2, p.1 * p.2)` are injective and
take values in `U ×ˢ S` and `V ×ˢ S` respectively.  Comparing cardinalities
gives `|G| ≤ |U| |S|` and `|G| ≤ |V| |S|`.

As a special case, the product set `A·A` is the image of `A ×ˢ A`, so
`|A·A| ≤ |A|²`.
-/

namespace Impl.Incidence.GridMultiplicativeDegree

open Finset

theorem graph_degree_sums :
    ∀ {α : Type} [CommGroup α] [DecidableEq α]
      (U V : Finset α) (G : Finset (α × α)) (S : Finset α),
      G ⊆ U ×ˢ V →
      (G.image fun p => p.1 * p.2) ⊆ S →
      (G.card : ℝ) ≤ (U.card : ℝ) * (S.card : ℝ) ∧
      (G.card : ℝ) ≤ (V.card : ℝ) * (S.card : ℝ) := by
  intro α instGroup instDecEq U V G S hGUV hGS
  classical
  let fU : α × α → α × α := fun p => (p.1, p.1 * p.2)
  let fV : α × α → α × α := fun p => (p.2, p.1 * p.2)
  have hfU : Function.Injective fU := by
    intro p q h
    dsimp [fU] at h
    rw [Prod.ext_iff] at h
    have h1 : p.1 = q.1 := h.1
    have h2 : p.1 * p.2 = q.1 * q.2 := h.2
    have h2' : p.1 * p.2 = p.1 * q.2 := by
      calc
        p.1 * p.2 = q.1 * q.2 := h2
        _ = p.1 * q.2 := by rw [h1]
    refine Prod.ext h1 ?_
    calc
      p.2 = p.1⁻¹ * (p.1 * p.2) := by simp
      _ = p.1⁻¹ * (p.1 * q.2) := by rw [h2']
      _ = q.2 := by simp
  have hfV : Function.Injective fV := by
    intro p q h
    dsimp [fV] at h
    rw [Prod.ext_iff] at h
    have h1 : p.2 = q.2 := h.1
    have h2 : p.1 * p.2 = q.1 * q.2 := h.2
    have h2' : p.1 * p.2 = q.1 * p.2 := by
      calc
        p.1 * p.2 = q.1 * q.2 := h2
        _ = q.1 * p.2 := by rw [h1]
    refine Prod.ext ?_ h1
    calc
      p.1 = (p.1 * p.2) * p.2⁻¹ := by simp
      _ = (q.1 * p.2) * p.2⁻¹ := by rw [h2']
      _ = q.1 := by simp
  have hImU : G.image fU ⊆ U ×ˢ S := by
    intro z hz
    rcases mem_image.mp hz with ⟨p, hp, rfl⟩
    dsimp [fU]
    have hpUV : p ∈ U ×ˢ V := hGUV hp
    exact mem_product.mpr ⟨(mem_product.mp hpUV).1,
      hGS (mem_image.mpr ⟨p, hp, rfl⟩)⟩
  have hImV : G.image fV ⊆ V ×ˢ S := by
    intro z hz
    rcases mem_image.mp hz with ⟨p, hp, rfl⟩
    dsimp [fV]
    have hpUV : p ∈ U ×ˢ V := hGUV hp
    exact mem_product.mpr ⟨(mem_product.mp hpUV).2,
      hGS (mem_image.mpr ⟨p, hp, rfl⟩)⟩
  have hcardU_nat : G.card ≤ (U ×ˢ S).card := by
    have himg : (G.image fU).card = G.card := card_image_of_injective G hfU
    rw [← himg]
    exact card_le_card hImU
  have hcardV_nat : G.card ≤ (V ×ˢ S).card := by
    have himg : (G.image fV).card = G.card := card_image_of_injective G hfV
    rw [← himg]
    exact card_le_card hImV
  have hcardU_real : (G.card : ℝ) ≤ ((U ×ˢ S).card : ℝ) := by
    exact_mod_cast hcardU_nat
  have hcardV_real : (G.card : ℝ) ≤ ((V ×ˢ S).card : ℝ) := by
    exact_mod_cast hcardV_nat
  have hprodUS : ((U ×ˢ S).card : ℝ) = (U.card : ℝ) * (S.card : ℝ) := by
    simp
  have hprodVS : ((V ×ˢ S).card : ℝ) = (V.card : ℝ) * (S.card : ℝ) := by
    simp
  constructor
  · rw [hprodUS] at hcardU_real
    exact hcardU_real
  · rw [hprodVS] at hcardV_real
    exact hcardV_real

theorem prodset_card_le_sq :
    ∀ {α : Type} [CommGroup α] [DecidableEq α] (A : Finset α),
      ((Specs.MainStatement.prodset A A).card : ℝ) ≤ (A.card : ℝ) ^ 2 := by
  intro α instGroup instDecEq A
  classical
  have hnat : (Specs.MainStatement.prodset A A).card ≤ A.card * A.card := by
    rw [Specs.MainStatement.prodset]
    simpa using (card_image_le : ((A ×ˢ A).image fun p : α × α => p.1 * p.2).card ≤ (A ×ˢ A).card)
  have hreal : ((Specs.MainStatement.prodset A A).card : ℝ) ≤
      (A.card : ℝ) * (A.card : ℝ) := by
    exact_mod_cast hnat
  simpa [pow_two] using hreal

end Impl.Incidence.GridMultiplicativeDegree
