import BktEstimate.Specs.MainStatement
import BktEstimate.Impl.Combinatorics.SumsetFoundations
import BktEstimate.Impl.Incidence.ProjectiveGrid
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! BKT, §7.  Express a perpendicular bisector in the dual affine chart. -/
namespace Impl.Applications.Distance.PerpendicularBisectors

open Specs.MainStatement
open Impl.Incidence.ProjectiveGrid (affinePt affinePt_injective)
noncomputable section

variable {F : Type} [Field F]

private def quad (v : F × F) : F := v.1 ^ 2 + v.2 ^ 2

private lemma quad_sub_ne_zero (hn : ¬ IsSquare (-1 : F)) {a u : F × F}
    (ha : a ≠ u) : quad (a - u) ≠ 0 := by
  intro h
  change (a.1 - u.1) ^ 2 + (a.2 - u.2) ^ 2 = 0 at h
  by_cases hy : a.2 - u.2 = 0
  · rw [hy, zero_pow (by decide : 2 ≠ 0), add_zero] at h
    exact ha (Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp h)) (sub_eq_zero.mp hy))
  · apply hn
    refine ⟨(a.1 - u.1) / (a.2 - u.2), ?_⟩
    rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 hy)]
    linear_combination -h

/-- Radial inversion determines the two normalized coefficients of the line. -/
private def invert (v : F × F) : F × F := (v.1 / quad v, v.2 / quad v)

private lemma invert_twice {v : F × F} (hv : quad v ≠ 0) : invert (invert v) = v := by
  have hq : quad (invert v) = 1 / quad v := by
    change (v.1 / quad v) ^ 2 + (v.2 / quad v) ^ 2 = 1 / quad v
    rw [div_pow, div_pow, ← add_div]
    change quad v / quad v ^ 2 = 1 / quad v
    field_simp [hv]
    exact (sq _).symm
  change ((v.1 / quad v) / quad (invert v), (v.2 / quad v) / quad (invert v)) = v
  rw [hq, one_div, div_inv_eq_mul, div_inv_eq_mul, div_mul_cancel₀ _ hv, div_mul_cancel₀ _ hv]

/-- A dual affine representative with constant coefficient one. -/
private def bisector (v : F × F) : ProjLine F :=
  affinePt (-2 * (invert v).1) (-2 * (invert v).2)

private lemma bisector_inj (h2 : (2 : F) ≠ 0) {v w : F × F}
    (hv : quad v ≠ 0) (hw : quad w ≠ 0) (h : bisector v = bisector w) : v = w := by
  obtain ⟨hx, hy⟩ := affinePt_injective h
  have hi : invert v = invert w :=
    Prod.ext (mul_left_cancel₀ (neg_ne_zero.mpr h2) hx)
      (mul_left_cancel₀ (neg_ne_zero.mpr h2) hy)
  exact (invert_twice hv).symm.trans ((congrArg invert hi).trans (invert_twice hw))

private lemma incident_iff (x a u : F × F) (hq : quad (a - u) ≠ 0) :
    projIncident (affinePt (x.1 - u.1) (x.2 - u.2)) (bisector (a - u)) ↔
      sqDist x a = sqDist x u := by
  change (∑ i : Fin 3, ![x.1 - u.1, x.2 - u.2, (1 : F)] i *
    ![-2 * (invert (a - u)).1, -2 * (invert (a - u)).2, (1 : F)] i) = 0 ↔ _
  rw [Fin.sum_univ_three]
  change (x.1 - u.1) * (-2 * ((a.1 - u.1) / quad (a - u))) +
      (x.2 - u.2) * (-2 * ((a.2 - u.2) / quad (a - u))) + (1 : F) * 1 = 0 ↔ _
  rw [← mul_left_inj' hq, zero_mul, ← sub_eq_zero (a := sqDist x a) (b := sqDist x u)]
  apply Iff.of_eq
  congr 1
  field_simp [hq]
  simp only [quad, Prod.fst_sub, Prod.snd_sub, sqDist]
  ring

theorem bisector_incidence_embedding :
    ∀ (p : ℕ) [Fact p.Prime], p % 4 = 3 →
      ∀ u : ZMod p × ZMod p,
        ∃ (ι : ZMod p × ZMod p → ProjPoint (ZMod p))
          (ℓ : ZMod p × ZMod p → ProjLine (ZMod p)),
          Function.Injective ι ∧ Set.InjOn ℓ {a | a ≠ u} ∧
          ∀ x a : ZMod p × ZMod p, a ≠ u →
            (projIncident (ι x) (ℓ a) ↔ sqDist x a = sqDist x u) := by
  intro p hp hp4 u
  have hn : ¬ IsSquare (-1 : ZMod p) :=
    fun h => ZMod.exists_sq_eq_neg_one_iff.mp h hp4
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    apply hn
    exact ⟨1, by rw [one_mul, neg_eq_iff_add_eq_zero, one_add_one_eq_two, h]⟩
  refine ⟨fun x => affinePt (x.1 - u.1) (x.2 - u.2), fun a => bisector (a - u), ?_, ?_, ?_⟩
  · intro x y h
    obtain ⟨hx, hy⟩ := affinePt_injective h
    exact Prod.ext (sub_left_inj.mp hx) (sub_left_inj.mp hy)
  · intro a ha b hb h
    exact sub_left_inj.mp (bisector_inj h2 (quad_sub_ne_zero hn ha) (quad_sub_ne_zero hn hb) h)
  · intro x a ha
    exact incident_iff x a u (quad_sub_ne_zero hn ha)

end
end Impl.Applications.Distance.PerpendicularBisectors
