import Mathlib.Tactic

namespace Impl.Incidence.TypedGridProductPaths

open Finset

variable {α : Type} [CommGroup α] [DecidableEq α]

/-- Typed grid paths for a representation `(w, w')`: pairs `(z, a)` with
`z ∈ S`, `a ∈ U` and labels `z / w ∈ U`, `z / a ∈ V`, `a * w' ∈ S`. -/
def gridProductPaths (U V S : Finset α) (w w' : α) : Finset (α × α) :=
  (S ×ˢ U).filter fun p =>
    p.1 / w ∈ U ∧ p.1 / p.2 ∈ V ∧ p.2 * w' ∈ S

/-- Products admitting a representation whose path count is at least
`(uv)^2 / (L s^2)`. -/
noncomputable def goodGridProducts (U V S W : Finset α) (L : ℝ) : Finset α := by
  classical
  exact ((W ×ˢ W).filter fun p =>
    ((U.card : ℝ) * (V.card : ℝ)) ^ 2 ≤
      L * (S.card : ℝ) ^ 2 * ((gridProductPaths U V S p.1 p.2).card : ℝ)).image
    fun p => p.1 * p.2

/-- The label triple of a path; its coordinates lie in `U × V × S` and
`(second * third) / first = w * w'`. -/
private def labelTriple (w w' : α) (p : α × α) : α × α × α :=
  (p.1 / w, (p.1 / p.2, p.2 * w'))

/-- Fiber in `U × V × S` of the map `t ↦ (t.2.1 * t.2.2) / t.1`. -/
private def fiber (U V S : Finset α) (z : α) : Finset (α × α × α) :=
  (U ×ˢ (V ×ˢ S)).filter fun t => t.2.1 * t.2.2 / t.1 = z

/-- The label map is injective on paths for a fixed representation and lands
in the fiber of the product `w * w'`. -/
private lemma card_paths_le_fiber (U V S : Finset α) (w w' : α) :
    (gridProductPaths U V S w w').card ≤ (fiber U V S (w * w')).card := by
  classical
  unfold gridProductPaths fiber
  apply card_le_card_of_injOn (labelTriple w w')
  · intro p hp
    rw [mem_filter] at hp
    rcases hp with ⟨hpbase, hU, hV, hS⟩
    rw [mem_filter]
    constructor
    · rw [mem_product]
      exact ⟨hU, mem_product.mpr ⟨hV, hS⟩⟩
    · change (p.1 / p.2) * (p.2 * w') / (p.1 / w) = w * w'
      simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  · intro p hp q hq heq
    change (p.1 / w, (p.1 / p.2, p.2 * w')) =
      (q.1 / w, (q.1 / q.2, q.2 * w')) at heq
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨h1, h2, h3⟩
    have hp1 : p.1 = q.1 := by
      have h := congrArg (fun x : α => x * w) h1
      simpa [div_eq_mul_inv, mul_assoc] using h
    have hp2 : p.2 = q.2 := by
      have h := congrArg (fun x : α => x * w⁻¹) h3
      simpa [div_eq_mul_inv, mul_assoc] using h
    exact Prod.ext hp1 hp2

/-- Count products with abundant typed paths.  Choosing one good
representation per product embeds the path counts into pairwise disjoint
fibers of `U × V × S`, whose total size is `uvs`. -/
theorem card_good_grid_products_mul_le :
    ∀ {α : Type} [CommGroup α] [DecidableEq α] (U V S W : Finset α) (L : ℝ),
      U.Nonempty → V.Nonempty → 0 ≤ L →
      ((goodGridProducts U V S W L).card : ℝ) * ((U.card : ℝ) * (V.card : ℝ)) ≤
        L * (S.card : ℝ) ^ 3 := by
  classical
  intro α _ _ U V S W L hU hV hL
  let uv : ℝ := (U.card : ℝ) * (V.card : ℝ)
  let s : ℝ := S.card
  let goodPairs : Finset (α × α) := (W ×ˢ W).filter fun p =>
    uv ^ 2 ≤ L * s ^ 2 * ((gridProductPaths U V S p.1 p.2).card : ℝ)
  let proj : α × α → α := fun p => p.1 * p.2
  let G : Finset α := goodGridProducts U V S W L
  have hG : G = goodPairs.image proj := by
    rfl
  let rep : α → α × α := fun z =>
    if hz : z ∈ goodPairs.image proj then Classical.choose (mem_image.mp hz)
    else Classical.arbitrary (α × α)
  have rep_mem (z : α) (hz : z ∈ G) : rep z ∈ goodPairs := by
    have hz' : z ∈ goodPairs.image proj := by simpa [hG] using hz
    dsimp [rep]
    rw [dif_pos hz']
    exact (Classical.choose_spec (mem_image.mp hz')).1
  have rep_proj (z : α) (hz : z ∈ G) : proj (rep z) = z := by
    have hz' : z ∈ goodPairs.image proj := by simpa [hG] using hz
    dsimp [rep]
    rw [dif_pos hz']
    exact (Classical.choose_spec (mem_image.mp hz')).2
  have hgood (z : α) (hz : z ∈ G) :
      uv ^ 2 ≤ L * s ^ 2 * ((fiber U V S z).card : ℝ) := by
    have hrep := rep_mem z hz
    have hcond := (mem_filter.mp hrep).2
    have hproj : (rep z).1 * (rep z).2 = z := by
      simpa [proj] using rep_proj z hz
    have hleNat := card_paths_le_fiber U V S (rep z).1 (rep z).2
    have hleReal : ((gridProductPaths U V S (rep z).1 (rep z).2).card : ℝ) ≤
        ((fiber U V S ((rep z).1 * (rep z).2)).card : ℝ) := by
      exact_mod_cast hleNat
    rw [hproj] at hleReal
    calc
      uv ^ 2 ≤ L * s ^ 2 *
          ((gridProductPaths U V S (rep z).1 (rep z).2).card : ℝ) := hcond
      _ ≤ L * s ^ 2 * ((fiber U V S z).card : ℝ) := by
        exact mul_le_mul_of_nonneg_left hleReal (mul_nonneg hL (sq_nonneg s))
  have hsumNat : ∑ z ∈ G, (fiber U V S z).card ≤ (U ×ˢ (V ×ˢ S)).card := by
    change ∑ z ∈ G,
      ((U ×ˢ (V ×ˢ S)).filter fun t => t.2.1 * t.2.2 / t.1 = z).card ≤
        (U ×ˢ (V ×ˢ S)).card
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le _ _
  have hsum : ∑ z ∈ G, ((fiber U V S z).card : ℝ) ≤
      ((U ×ˢ (V ×ˢ S)).card : ℝ) := by
    exact_mod_cast hsumNat
  have hmain : (G.card : ℝ) * uv ^ 2 ≤ L * s ^ 2 * ((U ×ˢ (V ×ˢ S)).card : ℝ) := by
    calc
      (G.card : ℝ) * uv ^ 2 = ∑ z ∈ G, uv ^ 2 := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ z ∈ G, L * s ^ 2 * ((fiber U V S z).card : ℝ) := by
        exact sum_le_sum (fun z hz => hgood z hz)
      _ = L * s ^ 2 * ∑ z ∈ G, ((fiber U V S z).card : ℝ) := by
        rw [← mul_sum]
      _ ≤ L * s ^ 2 * ((U ×ˢ (V ×ˢ S)).card : ℝ) := by
        exact mul_le_mul_of_nonneg_left hsum (mul_nonneg hL (sq_nonneg s))
  have huv : 0 < uv := by
    dsimp [uv]
    exact mul_pos (Nat.cast_pos.mpr hU.card_pos) (Nat.cast_pos.mpr hV.card_pos)
  have hcardT : ((U ×ˢ (V ×ˢ S)).card : ℝ) = uv * s := by
    dsimp [uv, s]
    simp [card_product, Nat.cast_mul]
    ring
  rw [hcardT] at hmain
  have hfinal : (G.card : ℝ) * uv * uv ≤ (L * s ^ 3) * uv := by
    calc
      (G.card : ℝ) * uv * uv = (G.card : ℝ) * uv ^ 2 := by ring
      _ ≤ L * s ^ 2 * (uv * s) := hmain
      _ = (L * s ^ 3) * uv := by ring
  have hres : (G.card : ℝ) * uv ≤ L * s ^ 3 := (mul_le_mul_right huv).mp hfinal
  simpa [G, uv, s] using hres

end Impl.Incidence.TypedGridProductPaths
