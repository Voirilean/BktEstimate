import BktEstimate.Specs.WolffGeometry
import BktEstimate.Impl.Applications.Wolff.Hairbrush.RefinedLowerCount
import BktEstimate.Impl.Applications.Wolff.Hairbrush.OffStemIncidences
import BktEstimate.Impl.Applications.Wolff.Hairbrush.SharedEndpointPlanes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Impl.Applications.Wolff.Hairbrush.Main

open Specs.MainStatement Specs.WolffGeometry
open Impl.Applications.Wolff.Hairbrush.RefinedLowerCount (refined_lower_count)
open Impl.Applications.Wolff.Hairbrush.OffStemIncidences (off_stem_bound)
open Impl.Applications.Wolff.Hairbrush.SharedEndpointPlanes (bad_pairs_plane_cover)
open Classical

private theorem lower_arithmetic {n D h : ℝ} (hd : 64 ≤ D) (hn : D ^ 8 ≤ n)
    (hc : (n ^ 2 / D ^ 3 - 2) * (n / D ^ 3 - 1) ≤ h + 2 * (D * n ^ 2)) :
    n ^ 3 / D ^ 7 ≤ h := by
  have hd1 : 1 ≤ D := by linarith
  have hd0 : 0 < D := by linarith
  have hn4 : 4 * D ^ 3 ≤ n :=
    calc
      _ ≤ D * D ^ 3 := by gcongr; linarith
      _ = D ^ 4 := by ring
      _ ≤ D ^ 8 := pow_le_pow_right₀ hd1 (by decide)
      _ ≤ n := hn
  have hn1 : 1 ≤ n := le_trans (one_le_pow₀ hd1) hn
  have hn0 : 0 < n := by linarith
  have h1 : 4 ≤ n / D ^ 3 := (le_div_iff₀ (by positivity)).2 hn4
  have h2 : 4 ≤ n ^ 2 / D ^ 3 :=
    (le_div_iff₀ (by positivity)).2 (hn4.trans (by nlinarith))
  have hlow : n ^ 3 / D ^ 7 + 2 * (D * n ^ 2) ≤ n ^ 2 / D ^ 3 / 2 * (n / D ^ 3 / 2) := by
    calc
      _ ≤ n ^ 3 / D ^ 7 + 2 * n ^ 3 / D ^ 7 := by
        apply add_le_add_left
        apply (le_div_iff₀ (by positivity)).2
        linarith only [mul_le_mul_of_nonneg_right hn (sq_nonneg n)]
      _ = 3 * n ^ 3 / D ^ 7 := by ring
      _ ≤ (D / 4 * n ^ 3) / D ^ 7 := by gcongr; linarith
      _ = _ := by field_simp; ring
  have hprod : n ^ 2 / D ^ 3 / 2 * (n / D ^ 3 / 2) ≤
      (n ^ 2 / D ^ 3 - 2) * (n / D ^ 3 - 1) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  exact le_of_add_le_add_right (hlow.trans (hprod.trans hc))

private theorem upper_arithmetic {n D h p : ℝ} (hd : 64 ≤ D) (hn : D ≤ n)
    (hh : 0 ≤ h) (hp : p ≤ D * n ^ 5)
    (hc : h * (n ^ 2 - 1) ^ 2 ≤ p * (n ^ 2 - 1 + D * n ^ 2)) :
    h ≤ n ^ 3 * D ^ 3 := by
  have hd0 : 0 < D := by linarith
  have hn0 : 0 < n := by linarith
  have hn2 : 2 ≤ n ^ 2 := by nlinarith [show 64 ≤ n from hd.trans hn]
  have hd2 : n ^ 2 ≤ D * n ^ 2 := le_mul_of_one_le_left (sq_nonneg n) (by linarith)
  apply le_of_mul_le_mul_right _ (show 0 < (n ^ 2 / 2) ^ 2 by positivity)
  calc
    _ ≤ h * (n ^ 2 - 1) ^ 2 := by gcongr; linarith
    _ ≤ p * (n ^ 2 - 1 + D * n ^ 2) := hc
    _ ≤ D * n ^ 5 * (2 * D * n ^ 2) :=
      mul_le_mul hp (by linarith) (by linarith) (by positivity)
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right (show 8 ≤ D by linarith)
        (show 0 ≤ D ^ 2 * n ^ 7 by positivity)]

theorem brush_sizes :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (n D : ℝ) (M : Family F),
      Scale F n D → Core M n D →
      ∀ P : Finset (Point F), (P.card : ℝ) ≤ D * n ^ 5 → (∀ l ∈ M, l ⊆ P) →
        ∀ a ∈ M, ∀ b ∈ M, Skew a b → ∀ s ∈ M, Joins a b s →
          n ^ 3 / D ^ 7 ≤ ((brush M a b s).card : ℝ) ∧
          ((brush M a b s).card : ℝ) ≤ n ^ 3 * D ^ 3 := by
  intro F _ _ _ n D M sc core P hp hsub a ha b hb hab s hs hjoin
  have hD : 1 ≤ D := by linarith [sc.loss]
  have hn : D ^ 8 ≤ n := (pow_le_pow_right₀ hD (by decide : 8 ≤ 80)).trans sc.room
  constructor
  · exact lower_arithmetic sc.loss hn
      (refined_lower_count n D M sc core a ha b hb hab s hs hjoin)
  have hM : brush M a b s ⊆ M := Finset.filter_subset _ _
  have hlines : Lines (brush M a b s) := fun l hl => core.lines l (hM hl)
  have hplane : PlaneBound (brush M a b s) (D * n ^ 2) := by
    intro π hπ
    refine le_trans ?_ (core.planes π hπ)
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter (fun l => l ⊆ π) hM)
  have hgood : ∀ l ∈ brush M a b s, l ≠ s ∧ Meets l s ∧ l ⊆ P := by
    intro l hl
    obtain ⟨hlm, hls, hla, _⟩ := Finset.mem_filter.mp hl
    refine ⟨?_, hls, hsub l hlm⟩
    rintro rfl
    obtain ⟨x, hxl, hxa⟩ := hjoin.1
    exact Finset.disjoint_left.mp hla hxl hxa
  have hu := off_stem_bound s (brush M a b s) P (D * n ^ 2)
    (core.lines s hs) hlines hplane (mul_nonneg (by linarith) (sq_nonneg n)) hgood
  rw [sc.size] at hu
  have hdn : D ≤ n := (le_self_pow₀ hD (by decide : 8 ≠ 0)).trans hn
  exact upper_arithmetic sc.loss hdn (by positivity) hp hu

theorem shared_endpoint_bound :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (M T : Family F) (B : ℝ),
      Lines M → PlaneBound M B → T ⊆ M →
      ∀ a ∈ M, ∀ b ∈ M, Skew a b → (∀ t ∈ T, Joins a b t) →
        ∀ s ∈ T, ((badPairs M T a b s).card : ℝ) ≤ 2 * B ^ 2 := by
  intro F _ _ _ M T B hl hp ht a ha b hb hab hj s hs
  obtain ⟨π₀, π₁, hπ₀, hπ₁, hcover⟩ :=
    bad_pairs_plane_cover M T hl ht a ha b hb hab hj s hs
  let U (π : Line F) := M.filter fun l => l ⊆ π
  have hbound (π : Line F) (hπ : IsPlane3 π) : (((U π) ×ˢ (U π)).card : ℝ) ≤ B ^ 2 := by
    rw [Finset.card_product, Nat.cast_mul, ← sq]
    exact pow_le_pow_left₀ (by positivity) (hp π hπ) 2
  have hsub : badPairs M T a b s ⊆ (U π₀ ×ˢ U π₀) ∪ (U π₁ ×ˢ U π₁) := by
    intro p h
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp h).1
    have hleft := ht h₁
    have hright : p.2 ∈ M := (Finset.mem_filter.mp h₂).1
    have hmem (π : Line F) (hh : p.1 ⊆ π ∧ p.2 ⊆ π) : p ∈ U π ×ˢ U π :=
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hleft, hh.1⟩,
        Finset.mem_filter.mpr ⟨hright, hh.2⟩⟩
    exact Finset.mem_union.mpr ((hcover p h).imp (hmem π₀) (hmem π₁))
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [two_mul]
  refine le_trans ?_ (add_le_add (hbound π₀ hπ₀) (hbound π₁ hπ₁))
  exact_mod_cast hc

end Impl.Applications.Wolff.Hairbrush.Main
