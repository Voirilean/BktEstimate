import BktEstimate.Specs.WolffRegulus
import Mathlib.Tactic.Ring

namespace Impl.Applications.Wolff.Regulus.QuadraticSections.Main

open Specs.MainStatement Specs.WolffGeometry Specs.WolffRegulus

variable {F : Type} [Field F]

/-- Three distinct roots suffice even in characteristic two. -/
private lemma quadratic_zero (a b c x y z : F) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (hx : a * x ^ 2 + b * x + c = 0) (hy : a * y ^ 2 + b * y + c = 0)
    (hz : a * z ^ 2 + b * z + c = 0) (t : F) : a * t ^ 2 + b * t + c = 0 := by
  have slope (u : F) (hu : x ≠ u) (h : a * u ^ 2 + b * u + c = 0) :
      a * (x + u) + b = 0 := by
    refine (mul_eq_zero.mp (show (x - u) * (a * (x + u) + b) = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr hu)
    calc
      _ = (a * x ^ 2 + b * x + c) - (a * u ^ 2 + b * u + c) := by ring
      _ = 0 := by rw [hx, h, sub_self]
  have h₁ := slope y hxy hy
  have h₂ := slope z hxz hz
  have ha : a * (y - z) = 0 := by
    calc
      _ = (a * (x + y) + b) - (a * (x + z) + b) := by ring
      _ = 0 := by rw [h₁, h₂, sub_self]
  have ha' := (mul_eq_zero.mp ha).resolve_right (sub_ne_zero.mpr hyz)
  have hb : b = 0 := by simpa [ha'] using h₁
  simpa [ha', hb] using hx

/-- The homogeneous coordinate of the direction is zero, that of the origin is one. -/
private lemma det_on_line (E : RegulusFrame F) (p v : Point F) :
    ∃ a b c : F, ∀ t : F, matrixDet (E (p + t • v, 1)) = a * t ^ 2 + b * t + c := by
  let m := E (p, 1)
  let n := E (v, 0)
  refine ⟨matrixDet n, m.1.1 * n.2.2 + n.1.1 * m.2.2 - m.1.2 * n.2.1 - n.1.2 * m.2.1,
    matrixDet m, ?_⟩
  intro t
  have lift : ((p + t • v, 1) : Hom4 F) = (p, 1) + t • ((v, 0) : Hom4 F) := by
    apply Prod.ext
    · rfl
    · change (1 : F) = 1 + t * 0
      simp
  rw [lift, map_add, map_smul]
  change (m.1.1 + t * n.1.1) * (m.2.2 + t * n.2.2) -
      (m.1.2 + t * n.1.2) * (m.2.1 + t * n.2.1) = _
  unfold matrixDet
  ring

variable [Fintype F] [DecidableEq F]

private lemma on_regulus (E : RegulusFrame F) (x : Point F) :
    x ∈ regulus E ↔ matrixDet (E (x, 1)) = 0 := by simp [regulus]

private lemma three_points (E : RegulusFrame F) (l : Line F) (hl : IsLine3 l)
    {x y z : Point F} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x ∈ l ∩ regulus E) (hy : y ∈ l ∩ regulus E) (hz : z ∈ l ∩ regulus E) :
    l ⊆ regulus E := by
  obtain ⟨p, v, _, rfl⟩ := hl
  rw [Finset.mem_inter, Finset.mem_image, on_regulus] at hx hy hz
  obtain ⟨⟨r, _, rfl⟩, hr⟩ := hx
  obtain ⟨⟨s, _, rfl⟩, hs⟩ := hy
  obtain ⟨⟨u, _, rfl⟩, hu⟩ := hz
  obtain ⟨a, b, c, h⟩ := det_on_line E p v
  intro w hw
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hw
  rw [on_regulus, h]
  rw [h] at hr hs hu
  exact quadratic_zero a b c r s u (fun e => hxy (by rw [e])) (fun e => hxz (by rw [e]))
    (fun e => hyz (by rw [e])) hr hs hu t

theorem regulus_secants (E : RegulusFrame F) (l : Line F) (hl : IsLine3 l)
    (hnot : ¬ l ⊆ regulus E) : (l ∩ regulus E).card ≤ 2 := by
  by_contra! h
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp h
  exact hnot (three_points E l hl hxy hxz hyz hx hy hz)

theorem regulus_transversals (E : RegulusFrame F) (a b c : Line F)
    (he : Adapted E a b c) (hab : Disjoint a b) (hac : Disjoint a c) (hbc : Disjoint b c)
    (l : Line F) (hl : IsLine3 l) (hj : Joins a b l) (hm : Meets l c) : l ⊆ regulus E := by
  obtain ⟨⟨x, hxl, hxa⟩, ⟨y, hyl, hyb⟩⟩ := hj
  obtain ⟨z, hzl, hzc⟩ := hm
  have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hab hxa (h.symm ▸ hyb)
  have hxz : x ≠ z := fun h => Finset.disjoint_left.mp hac hxa (h.symm ▸ hzc)
  have hyz : y ≠ z := fun h => Finset.disjoint_left.mp hbc hyb (h.symm ▸ hzc)
  apply three_points E l hl hxy hxz hyz
  · exact Finset.mem_inter.mpr ⟨hxl, (on_regulus E x).mpr (by simp [matrixDet, he.1 x hxa])⟩
  · exact Finset.mem_inter.mpr ⟨hyl, (on_regulus E y).mpr (by simp [matrixDet, he.2.1 y hyb])⟩
  · refine Finset.mem_inter.mpr ⟨hzl, (on_regulus E z).mpr ?_⟩
    rw [matrixDet, he.2.2 z hzc, mul_comm, sub_self]

end Impl.Applications.Wolff.Regulus.QuadraticSections.Main
