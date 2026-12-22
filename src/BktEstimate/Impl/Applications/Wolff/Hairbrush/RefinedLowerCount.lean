import BktEstimate.Specs.WolffGeometry
import BktEstimate.Impl.Applications.Wolff.AffineGeometry.Main
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Impl.Applications.Wolff.Hairbrush.RefinedLowerCount

open Specs.MainStatement Specs.WolffGeometry
open Impl.Applications.Wolff.AffineGeometry.Main (line_eq line_in_plane spanning_plane)
open Classical

private theorem erase_loss {α : Type} [DecidableEq α] (S : Finset α) (x : α) :
    (S.card : ℝ) ≤ ((S.erase x).card : ℝ) + 1 := by
  by_cases hx : x ∈ S
  · exact le_of_eq (by exact_mod_cast (Finset.card_erase_add_one hx).symm)
  · rw [Finset.erase_eq_of_not_mem hx]
    linarith

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- A line meeting the stem away from a fixed base endpoint either avoids
the base or is contained in the plane spanned by the stem and the base. -/
private theorem plane_exception {s a h π : Line F} {p x : Point F}
    (hs : IsLine3 s) (ha : IsLine3 a) (hh : IsLine3 h)
    (hsa : s ≠ a) (hp : p ∈ s) (hpa : p ∈ a)
    (hx : x ∈ s) (hxh : x ∈ h) (hxp : x ≠ p)
    (hπ : IsPlane3 π) (hsπ : s ⊆ π) (haπ : a ⊆ π) :
    Disjoint h a ∨ h ⊆ π := by
  by_cases hd : Disjoint h a
  · exact Or.inl hd
  obtain ⟨y, hyh, hya⟩ := Finset.not_disjoint_iff.mp hd
  have hxy : x ≠ y := by
    intro e
    subst y
    exact hsa (line_eq s a x p hs ha hxp hx hp hya hpa)
  exact Or.inr (line_in_plane h π x y hh hπ hxy hxh hyh (hsπ hx) (haπ hya))

theorem refined_lower_count :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (n D : ℝ) (M : Family F),
      Scale F n D → Core M n D →
      ∀ a ∈ M, ∀ b ∈ M, Skew a b → ∀ s ∈ M, Joins a b s →
        (n ^ 2 / D ^ 3 - 2) * (n / D ^ 3 - 1) ≤
          ((brush M a b s).card : ℝ) + 2 * (D * n ^ 2) := by
  intro F _ _ _ n D M scale core a ha b hb hab s hs joins
  obtain ⟨⟨p, hps, hpa⟩, ⟨q, hqs, hqb⟩⟩ := joins
  have hsa : s ≠ a := fun e => Finset.disjoint_left.mp hab.1 (e ▸ hqs) hqb
  have hsb : s ≠ b := fun e => Finset.disjoint_left.mp hab.1 hpa (e ▸ hps)
  have ls := core.lines s hs
  have la := core.lines a ha
  have lb := core.lines b hb
  obtain ⟨πa, hπa, hsaπ, haπ⟩ := spanning_plane s a ls la hsa ⟨p, hps, hpa⟩
  obtain ⟨πb, hπb, hsbπ, hbπ⟩ := spanning_plane s b ls lb hsb ⟨q, hqs, hqb⟩
  let through (x : Point F) := M.filter fun l => x ∈ l
  let R := s.filter fun x => n / D ^ 3 ≤ ((through x).card : ℝ)
  let X := (R.erase p).erase q
  let choices (x : Point F) := (through x).erase s
  have hX : n ^ 2 / D ^ 3 - 2 ≤ (X.card : ℝ) := by
    have hr : n ^ 2 / D ^ 3 ≤ (R.card : ℝ) := core.rich s hs
    dsimp only [X]
    linarith only [hr, erase_loss R p, erase_loss (R.erase p) q]
  have good (x : Point F) (hx : x ∈ X) :
      x ∈ s ∧ x ≠ p ∧ x ≠ q ∧ n / D ^ 3 - 1 ≤ ((choices x).card : ℝ) := by
    obtain ⟨hxq, hxp'⟩ := Finset.mem_erase.mp hx
    obtain ⟨hxp, hxr⟩ := Finset.mem_erase.mp hxp'
    obtain ⟨hxs, hdeg⟩ := Finset.mem_filter.mp hxr
    refine ⟨hxs, hxp, hxq, ?_⟩
    dsimp only [choices]
    linarith only [hdeg, erase_loss (through x) s]
  -- Each line different from s determines its point of intersection with s.
  have separate : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (choices x) (choices y) := by
    intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro h hxh hyh
    obtain ⟨hne, hxt⟩ := Finset.mem_erase.mp hxh
    obtain ⟨hm, hxl⟩ := Finset.mem_filter.mp hxt
    have hyl := (Finset.mem_filter.mp (Finset.mem_erase.mp hyh).2).2
    exact hne (line_eq h s x y (core.lines h hm) ls hxy hxl hyl
      (good x hx).1 (good y hy).1)
  have hfactor : 0 ≤ n / D ^ 3 - 1 := by
    have hd : 1 ≤ D := by linarith only [scale.loss]
    have hd0 : 0 < D := by linarith only [hd]
    exact sub_nonneg.mpr ((one_le_div (by positivity : 0 < D ^ 3)).mpr
      ((pow_le_pow_right₀ hd (by decide : 3 ≤ 80)).trans scale.room))
  have lower : (n ^ 2 / D ^ 3 - 2) * (n / D ^ 3 - 1) ≤
      ((X.biUnion choices).card : ℝ) := by
    rw [Finset.card_biUnion separate, Nat.cast_sum]
    refine (mul_le_mul_of_nonneg_right hX hfactor).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun x hx => (good x hx).2.2.2
  let A := M.filter fun l => l ⊆ πa
  let B := M.filter fun l => l ⊆ πb
  have cover : X.biUnion choices ⊆ brush M a b s ∪ (A ∪ B) := by
    intro h hh
    obtain ⟨x, hx, hhx⟩ := Finset.mem_biUnion.mp hh
    obtain ⟨hm, hxh⟩ := Finset.mem_filter.mp (Finset.mem_erase.mp hhx).2
    obtain ⟨hxs, hxp, hxq, _⟩ := good x hx
    have lh := core.lines h hm
    rw [Finset.mem_union, Finset.mem_union]
    rcases plane_exception ls la lh hsa hps hpa hxs hxh hxp hπa hsaπ haπ with da | sa
    · rcases plane_exception ls lb lh hsb hqs hqb hxs hxh hxq hπb hsbπ hbπ with db | sb
      · exact Or.inl (Finset.mem_filter.mpr ⟨hm, ⟨x, hxh, hxs⟩, da, db⟩)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hm, sb⟩))
    · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hm, sa⟩))
  have upper : (X.biUnion choices).card ≤ (brush M a b s).card + (A.card + B.card) :=
    (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le A B) _))
  have u : ((X.biUnion choices).card : ℝ) ≤ (brush M a b s).card +
      ((A.card : ℝ) + (B.card : ℝ)) := by exact_mod_cast upper
  have ua : (A.card : ℝ) ≤ D * n ^ 2 := core.planes πa hπa
  have ub : (B.card : ℝ) ≤ D * n ^ 2 := core.planes πb hπb
  exact lower.trans (u.trans (by linarith only [ua, ub]))

end Impl.Applications.Wolff.Hairbrush.RefinedLowerCount
