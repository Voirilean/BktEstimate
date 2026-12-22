import BktEstimate.Specs.WolffRegulus
import BktEstimate.Impl.Applications.Wolff.AffineGeometry.Main
import Mathlib.Tactic.Ring

/-! The two families of generators of the determinant quadric in BKT §8. -/
namespace Impl.Applications.Wolff.Regulus.RulingClassification.Main

open Specs.MainStatement Specs.WolffGeometry Specs.WolffRegulus

variable {F : Type} [Field F]

private def dir : Option F → Row2 F
  | none => (0, 1)
  | some r => (1, r)

private def outer (u v : Row2 F) : Block2 F := (u.1 • v, u.2 • v)

/-- Two vectors with vanishing minor share a projective direction, including
when either vector is zero. The vertical direction is represented by none. -/
private theorem common_dir (u v : Row2 F)
    (h : u.1 * v.2 - u.2 * v.1 = 0) :
    ∃ (i : Option F) (a b : F), u = a • dir i ∧ v = b • dir i := by
  obtain ⟨p, q⟩ := u
  obtain ⟨r, s⟩ := v
  change p * s - q * r = 0 at h
  by_cases hp : p = 0
  · by_cases hr : r = 0
    · exact ⟨none, q, s, by ext <;> simp [dir, hp], by ext <;> simp [dir, hr]⟩
    have hq : q = 0 := by
      apply (mul_eq_zero.mp (show q * r = 0 by simpa [hp] using (sub_eq_zero.mp h).symm)).resolve_right hr
    refine ⟨some (s / r), 0, r, by simp [hp, hq], ?_⟩
    apply Prod.ext
    · exact (mul_one r).symm
    · change s = r * (s / r)
      rw [← mul_div_assoc, eq_div_iff hr, mul_comm]
  refine ⟨some (q / p), p, r, ?_, ?_⟩
  · apply Prod.ext
    · exact (mul_one p).symm
    · change q = p * (q / p)
      rw [← mul_div_assoc, eq_div_iff hp, mul_comm]
  · apply Prod.ext
    · exact (mul_one r).symm
    · change s = r * (q / p)
      rw [← mul_div_assoc, eq_div_iff hp, mul_comm s, mul_comm r]
      exact sub_eq_zero.mp h

private theorem factor (m : Block2 F) (hm : matrixDet m = 0) :
    ∃ u v : Row2 F, m = outer u v := by
  obtain ⟨i, a, b, ha, hb⟩ := common_dir m.1 m.2 hm
  exact ⟨(a,b), dir i, Prod.ext ha hb⟩

private theorem det_mix (u v w z : Row2 F) (s t : F) :
    matrixDet (s • outer u v + t • outer w z) =
      s * t * ((u.1 * w.2 - u.2 * w.1) * (v.1 * z.2 - v.2 * z.1)) := by
  simp [matrixDet, outer]
  ring

private theorem col_mix (i : Option F) (v z : Row2 F) (s t a b : F) :
    s • outer (a • dir i) v + t • outer (b • dir i) z =
      rulingParam (false, i) ((s * a) • v + (t * b) • z) := by
  cases i <;> ext <;> simp [outer, dir, rulingParam] <;> ring

private theorem row_mix (i : Option F) (u w : Row2 F) (s t a b : F) :
    s • outer u (a • dir i) + t • outer w (b • dir i) =
      rulingParam (true, i) ((s * a) • u + (t * b) • w) := by
  cases i <;> ext <;> simp [outer, dir, rulingParam] <;> ring

private theorem third_parameter [Fintype F] [DecidableEq F] (h : 3 ≤ Fintype.card F) :
    ∃ t : F, t ≠ 0 ∧ t ≠ 1 := by
  by_contra hn
  have hs : Finset.univ ⊆ ({0, 1} : Finset F) := by
    intro t _
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases ht : t = 0
    · exact Or.inl ht
    · exact Or.inr (by_contra fun ht' => hn ⟨t, ht, ht'⟩)
  have hc := Finset.card_le_card hs
  rw [Finset.card_univ, Finset.card_pair zero_ne_one] at hc
  omega

theorem line_in_ruling :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (E : RegulusFrame F) (l : Line F),
      3 ≤ Fintype.card F → IsLine3 l → l ⊆ regulus E →
      ∃ i : RulingIndex F, InRuling E l i := by
  intro F _ _ _ E l hq hl hsub
  obtain ⟨p, d, _, rfl⟩ := hl
  have hdet (t : F) : matrixDet (E (p + t • d, 1)) = 0 :=
    (Finset.mem_filter.mp (hsub (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩))).2
  obtain ⟨u, v, hA⟩ := factor (E (p, 1)) (by simpa using hdet 0)
  obtain ⟨w, z, hB⟩ := factor (E (p + d, 1)) (by simpa using hdet 1)
  have hmix (t : F) : E (p + t • d, 1) = (1-t) • outer u v + t • outer w z := by
    rw [← hA, ← hB, ← map_smul, ← map_smul, ← map_add]
    apply congrArg E
    apply Prod.ext
    · change p + t • d = (1-t) • p + t • (p+d)
      rw [sub_smul, one_smul, smul_add, ← add_assoc, sub_add_cancel]
    · change (1 : F) = (1-t) * 1 + t * 1
      ring
  obtain ⟨t, ht0, ht1⟩ := third_parameter hq
  have h := hdet t
  rw [hmix, det_mix] at h
  have hminor := (mul_eq_zero.mp h).resolve_left (mul_ne_zero (sub_ne_zero.mpr ht1.symm) ht0)
  rcases mul_eq_zero.mp hminor with hc | hr
  · obtain ⟨i, a, b, ha, hb⟩ := common_dir u w hc
    refine ⟨(false, i), ?_⟩
    intro x hx
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
    rw [hmix, ha, hb]
    exact ⟨_, col_mix i v z (1-r) r a b⟩
  · obtain ⟨i, a, b, ha, hb⟩ := common_dir v z hr
    refine ⟨(true, i), ?_⟩
    intro x hx
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
    rw [hmix, ha, hb]
    exact ⟨_, row_mix i u w (1-r) r a b⟩

end Impl.Applications.Wolff.Regulus.RulingClassification.Main
