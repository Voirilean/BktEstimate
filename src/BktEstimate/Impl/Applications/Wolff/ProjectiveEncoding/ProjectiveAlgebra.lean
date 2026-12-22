import BktEstimate.Specs.WolffEncoding
import Mathlib.Tactic.Ring

/-! Projective coordinates for BKT, Lemma 8.4. -/
namespace Impl.Applications.Wolff.ProjectiveEncoding.ProjectiveAlgebra

open Specs.MainStatement Specs.WolffGeometry Specs.WolffEncoding

theorem pointCode_injective :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (p q : Stem F),
      pointCode p = pointCode q → p = q := by
  intro F _ _ _ p q h
  unfold pointCode at h
  obtain ⟨c, hc⟩ := Quotient.exact h
  have hc1 : (c : F) = 1 := by
    simpa [coords] using (congrFun hc 2).symm
  have hx : p.x = q.x := by
    simpa [coords, hc1] using congrFun hc 0
  have hy : p.y = q.y := by
    simpa [coords, hc1] using congrFun hc 1
  cases p
  cases q
  cases hx
  cases hy
  rfl

theorem proportional :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (d' d : Bristle F),
      lineCode d' = lineCode d →
      ∃ c : F, c ≠ 0 ∧ d'.u * d'.z = c * (d.u * d.z) ∧
        d'.v * (d'.z - 1) = c * (d.v * (d.z - 1)) ∧ d'.w = c * d.w := by
  intro F _ _ _ d' d h
  unfold lineCode at h
  obtain ⟨c, hc⟩ := Quotient.exact h
  exact ⟨c, c.ne_zero, congrFun hc 0, congrFun hc 1, congrFun hc 2⟩

theorem hit_incident :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (e : Frame F) (p : Stem F) (d : Bristle F),
      Meets (bristleLine e d) (stemLine e p) → projIncident (pointCode p) (lineCode d) := by
  intro F _ _ _ e p d h
  obtain ⟨a, ha, hb⟩ := h
  obtain ⟨r, _, hr⟩ := Finset.mem_image.mp ha
  obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hb
  obtain ⟨h₁, h₂, h₃⟩ := e.inj (hr.trans ht.symm)
  simp only [zero_add, one_mul] at h₁ h₂ h₃
  have hu : d.u * r = p.x * (1 - t) := h₁.trans (by ring)
  have hr0 : r ≠ 0 := by
    intro hzero
    have ht0 : t = 0 := (mul_eq_zero.mp (show p.y * t = 0 by
      rw [← h₂, hzero, mul_zero])).resolve_left p.hy
    exact p.hx (by simpa [hzero, ht0] using hu.symm)
  change (∑ i : Fin 3, coords p.x⁻¹ p.y⁻¹ 1 i *
    coords (d.u * d.z) (d.v * (d.z - 1)) d.w i) = 0
  rw [Fin.sum_univ_three]
  change p.x⁻¹ * (d.u * d.z) + p.y⁻¹ * (d.v * (d.z - 1)) + 1 * d.w = 0
  -- Multiplication by the bristle parameter works also at constant height.
  apply mul_right_cancel₀ hr0
  calc
    _ = (p.x⁻¹ * (d.u * r)) * d.z + (p.y⁻¹ * (d.v * r)) * (d.z - 1) + d.w * r := by ring
    _ = 0 * r := by
      rw [hu, h₂, inv_mul_cancel_left₀ p.hx, inv_mul_cancel_left₀ p.hy, ← h₃]
      ring

end Impl.Applications.Wolff.ProjectiveEncoding.ProjectiveAlgebra
