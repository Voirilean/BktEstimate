import BktEstimate.Specs.MainStatement
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.FiniteDimensional
import Mathlib.LinearAlgebra.LinearIndependent
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Impl.Incidence.ProjectiveGrid

open Classical FiniteDimensional Specs.MainStatement
open scoped BigOperators Matrix

noncomputable section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.deprecated false

local instance {P : Prop} : Decidable P := Classical.propDecidable P

/-! Projective representatives agree definitionally with those of card C06B. -/

def projPt100 (F : Type*) [Field F] : Specs.MainStatement.ProjPoint F :=
  Quotient.mk (Specs.MainStatement.dilationSetoid F)
    ⟨![1, 0, 0], fun h => one_ne_zero (congrFun h 0)⟩

def projPt010 (F : Type*) [Field F] : Specs.MainStatement.ProjPoint F :=
  Quotient.mk (Specs.MainStatement.dilationSetoid F)
    ⟨![0, 1, 0], fun h => one_ne_zero (congrFun h 1)⟩

def affinePt {F : Type*} [Field F] (x y : F) : Specs.MainStatement.ProjPoint F :=
  Quotient.mk (Specs.MainStatement.dilationSetoid F)
    ⟨![x, y, 1], fun h => one_ne_zero (congrFun h 2)⟩

private def dot3 {F : Type*} [Field F] (u v : Fin 3 → F) : F := ∑ i : Fin 3, u i * v i

private lemma dot3_expand {F : Type*} [Field F] (u v : Fin 3 → F) :
    dot3 u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [dot3, Fin.sum_univ_three]

private def cross3 {F : Type*} [Field F] (u v : Fin 3 → F) : Fin 3 → F :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

private lemma cross3_coord0 {F : Type*} [Field F] (u v : Fin 3 → F) :
    cross3 u v 0 = u 1 * v 2 - u 2 * v 1 := by
  simp [cross3]

private lemma cross3_coord1 {F : Type*} [Field F] (u v : Fin 3 → F) :
    cross3 u v 1 = u 2 * v 0 - u 0 * v 2 := by
  simp [cross3]

private lemma cross3_coord2 {F : Type*} [Field F] (u v : Fin 3 → F) :
    cross3 u v 2 = u 0 * v 1 - u 1 * v 0 := by
  simp [cross3]

private lemma dot_cross_left {F : Type*} [Field F] (u v : Fin 3 → F) :
    dot3 u (cross3 u v) = 0 := by
  rw [dot3_expand, cross3_coord0, cross3_coord1, cross3_coord2]
  ring

private lemma dot_cross_right {F : Type*} [Field F] (u v : Fin 3 → F) :
    dot3 v (cross3 u v) = 0 := by
  rw [dot3_expand, cross3_coord0, cross3_coord1, cross3_coord2]
  ring

private lemma cross_cross {F : Type*} [Field F] (n u v : Fin 3 → F) :
    cross3 n (cross3 u v) = (dot3 n v) • u - (dot3 n u) • v := by
  ext i
  fin_cases i <;>
    simp [cross3_coord0, cross3_coord1, cross3_coord2, dot3_expand, smul_eq_mul, sub_eq_add_neg] <;>
    ring

private lemma cross_coord_zero {F : Type*} [Field F] (u v : Fin 3 → F) (h : cross3 u v = 0) :
    u 1 * v 2 = u 2 * v 1 ∧ u 2 * v 0 = u 0 * v 2 ∧ u 0 * v 1 = u 1 * v 0 := by
  refine ⟨?_, ?_, ?_⟩
  · exact sub_eq_zero.mp (by simpa [cross3_coord0, Pi.zero_apply] using congrFun h 0)
  · exact sub_eq_zero.mp (by simpa [cross3_coord1, Pi.zero_apply] using congrFun h 1)
  · exact sub_eq_zero.mp (by simpa [cross3_coord2, Pi.zero_apply] using congrFun h 2)

private lemma exists_smul_of_cross_eq_zero {F : Type*} [Field F] {u v : Fin 3 → F}
    (hu : u ≠ 0) (h : cross3 u v = 0) : ∃ c : F, v = c • u := by
  obtain ⟨h0, h1, h2⟩ := cross_coord_zero u v h
  by_cases hu0 : u 0 ≠ 0
  · refine ⟨v 0 / u 0, ?_⟩
    ext i
    fin_cases i
    · simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hu0]
    · simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hu0]; linear_combination h2
    · simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hu0]
      have hidx : (⟨2, by decide⟩ : Fin 3) = 2 := by decide
      simp only [hidx]
      linear_combination h1.symm
  · push_neg at hu0
    by_cases hu1 : u 1 ≠ 0
    · refine ⟨v 1 / u 1, ?_⟩
      ext i
      fin_cases i
      · simp only [Pi.smul_apply, smul_eq_mul, hu0]
        have hv0 : v 0 = 0 := by
          have : u 1 * v 0 = 0 := by simpa [hu0] using h2.symm
          exact (mul_eq_zero.mp this).resolve_left hu1
        have hidx : (⟨0, by decide⟩ : Fin 3) = 0 := by decide
        simp only [hidx, hv0, hu0, zero_mul, mul_zero]
      · simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hu1]
      · simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hu1]
        have hidx : (⟨2, by decide⟩ : Fin 3) = 2 := by decide
        simp only [hidx]
        linear_combination h0
    · push_neg at hu1
      have hu2 : u 2 ≠ 0 := by
        intro hz
        apply hu
        ext i
        fin_cases i <;> (first | simp [hu0, hu1, hz])
      refine ⟨v 2 / u 2, ?_⟩
      ext i
      fin_cases i
      · simp only [Pi.smul_apply, smul_eq_mul, hu0]
        have hv0 : v 0 = 0 := by
          have : u 2 * v 0 = 0 := by simpa [hu0] using h1
          exact (mul_eq_zero.mp this).resolve_left hu2
        have hidx : (⟨0, by decide⟩ : Fin 3) = 0 := by decide
        simp only [hidx, hv0, hu0, zero_mul, mul_zero]
      · simp only [Pi.smul_apply, smul_eq_mul, hu1]
        have hv1 : v 1 = 0 := by
          have : u 2 * v 1 = 0 := by simpa [hu1] using h0.symm
          exact (mul_eq_zero.mp this).resolve_left hu2
        have hidx : (⟨1, by decide⟩ : Fin 3) = 1 := by decide
        simp only [hidx, hv1, hu1, zero_mul, mul_zero]
      · simp only [Pi.smul_apply, smul_eq_mul]
        have hidx : (⟨2, by decide⟩ : Fin 3) = 2 := by decide
        simp only [hidx]
        field_simp [hu2]

private lemma projPoint_mk_eq {F : Type*} [Field F] (u v : NonzeroVec3 F) :
    (Quotient.mk (dilationSetoid F) u : ProjPoint F) = Quotient.mk (dilationSetoid F) v ↔
      ∃ c : Fˣ, u.1 = (c : F) • v.1 := by
  simp [Quotient.eq, dilationSetoid]

private lemma projIncident_mk_mk {F : Type*} [Field F] (u v : NonzeroVec3 F) :
    projIncident (Quotient.mk (dilationSetoid F) u) (Quotient.mk (dilationSetoid F) v) ↔
      dot3 u.1 v.1 = 0 := by
  simp [projIncident, dot3]

private lemma projIncident_vec_out {F : Type*} [Field F] (v : Fin 3 → F) (hv : v ≠ 0)
    (l : ProjLine F) :
    projIncident (Quotient.mk (dilationSetoid F) ⟨v, hv⟩) l ↔ dot3 v (Quotient.out l).1 = 0 := by
  have hl : l = Quotient.mk (dilationSetoid F) (Quotient.out l) := (Quotient.out_eq l).symm
  rw [hl]
  simpa [dot3] using projIncident_mk_mk ⟨v, hv⟩ (Quotient.out l)

private lemma affine_vec_ne {F : Type*} [Field F] (x y : F) : (![x, y, 1] : Fin 3 → F) ≠ 0 := by
  intro h
  exact one_ne_zero (congrFun h 2)

private lemma std100_ne {F : Type*} [Field F] : (![1, 0, 0] : Fin 3 → F) ≠ 0 := by
  intro h
  exact one_ne_zero (congrFun h 0)

private lemma std010_ne {F : Type*} [Field F] : (![0, 1, 0] : Fin 3 → F) ≠ 0 := by
  intro h
  exact one_ne_zero (congrFun h 1)

private lemma std001_ne {F : Type*} [Field F] : (![0, 0, 1] : Fin 3 → F) ≠ 0 := by
  intro h
  exact one_ne_zero (congrFun h 2)

private lemma projPt100_eq_mk {F : Type*} [Field F] :
    projPt100 F = Quotient.mk (dilationSetoid F) ⟨![1, 0, 0], std100_ne⟩ := by
  unfold projPt100
  apply congrArg (Quotient.mk (dilationSetoid F))
  exact Subtype.ext rfl

private lemma projPt010_eq_mk {F : Type*} [Field F] :
    projPt010 F = Quotient.mk (dilationSetoid F) ⟨![0, 1, 0], std010_ne⟩ := by
  unfold projPt010
  apply congrArg (Quotient.mk (dilationSetoid F))
  exact Subtype.ext rfl

private lemma affinePt_eq_mk {F : Type*} [Field F] (x y : F) :
    affinePt x y = Quotient.mk (dilationSetoid F) ⟨![x, y, 1], affine_vec_ne x y⟩ := by
  unfold affinePt
  apply congrArg (Quotient.mk (dilationSetoid F))
  exact Subtype.ext rfl

private lemma affinePt_injective_aux {F : Type*} [Field F] {x₁ y₁ x₂ y₂ : F}
    (h : affinePt x₁ y₁ = affinePt x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  rw [affinePt_eq_mk, affinePt_eq_mk, projPoint_mk_eq] at h
  obtain ⟨c, hc⟩ := h
  have hc1 : (c : F) = 1 := by
    have h2 := congrFun hc 2
    simp [smul_eq_mul] at h2
    exact h2.symm
  constructor
  · have h0 := congrFun hc 0
    simp [smul_eq_mul, hc1] at h0
    exact h0
  · have h1 := congrFun hc 1
    simp [smul_eq_mul, hc1] at h1
    exact h1

theorem affinePt_injective :
    ∀ {F : Type} [Field F] {x₁ y₁ x₂ y₂ : F},
      affinePt x₁ y₁ = affinePt x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂ :=
  fun {_} {_} {_} {_} {_} {_} h => affinePt_injective_aux h

private lemma cross_ne_of_ne {F : Type*} [Field F] (u v : NonzeroVec3 F)
    (h : (Quotient.mk (dilationSetoid F) u : ProjPoint F) ≠ Quotient.mk _ v) :
    cross3 u.1 v.1 ≠ 0 := by
  intro hz
  obtain ⟨c, hc⟩ := exists_smul_of_cross_eq_zero u.2 hz
  have hc0 : c ≠ 0 := by
    intro h0
    apply v.2
    simpa [h0] using hc
  apply h
  have hu' : u.1 = (c⁻¹) • v.1 := by
    calc
      u.1 = c⁻¹ • (c • u.1) := by rw [inv_smul_smul₀ hc0]
      _ = c⁻¹ • v.1 := by rw [← hc]
  exact (projPoint_mk_eq u v).mpr ⟨Units.mk0 c⁻¹ (inv_ne_zero hc0), by
    simpa [Units.val_mk0] using hu'⟩

private def joinLine {F : Type*} [Field F] (p q : ProjPoint F) (hpq : p ≠ q) : ProjLine F :=
  Quotient.mk (dilationSetoid F)
    ⟨cross3 (Quotient.out p).1 (Quotient.out q).1,
      cross_ne_of_ne (Quotient.out p) (Quotient.out q) (by
        simpa [Quotient.out_eq] using hpq)⟩

private lemma projIncident_out_out {F : Type*} [Field F] (p : ProjPoint F) (l : ProjLine F) :
    projIncident p l ↔ dot3 (Quotient.out p).1 (Quotient.out l).1 = 0 := by
  rw [show p = Quotient.mk _ (Quotient.out p) from (Quotient.out_eq p).symm,
      show l = Quotient.mk _ (Quotient.out l) from (Quotient.out_eq l).symm]
  simpa [dot3] using projIncident_mk_mk (Quotient.out p) (Quotient.out l)

private lemma line_eq_of_two_points {F : Type*} [Field F] (p q : ProjPoint F) (hpq : p ≠ q)
    (l : ProjLine F) (hp : projIncident p l) (hq : projIncident q l) :
    l = joinLine p q hpq := by
  let u := (Quotient.out p).1
  let v := (Quotient.out q).1
  let n := (Quotient.out l).1
  have hcross : cross3 u v ≠ 0 :=
    cross_ne_of_ne (Quotient.out p) (Quotient.out q) (by simpa [Quotient.out_eq] using hpq)
  have hu : dot3 u n = 0 := (projIncident_out_out p l).mp hp
  have hv : dot3 v n = 0 := (projIncident_out_out q l).mp hq
  have horth : cross3 n (cross3 u v) = 0 := by
    rw [cross_cross]
    have hnu : dot3 n u = dot3 u n := by rw [dot3_expand, dot3_expand]; ring
    have hnv : dot3 n v = dot3 v n := by rw [dot3_expand, dot3_expand]; ring
    simp [hnu, hnv, hu, hv]
  obtain ⟨c, hc⟩ := exists_smul_of_cross_eq_zero (Quotient.out l).2 horth
  have hc0 : c ≠ 0 := by
    intro h0
    apply hcross
    simpa [h0] using hc
  have heq : (Quotient.mk (dilationSetoid F) ⟨cross3 u v, hcross⟩ : ProjLine F) =
      Quotient.mk _ (Quotient.out l) :=
    (projPoint_mk_eq _ _).mpr ⟨Units.mk0 c hc0, hc⟩
  rw [show l = Quotient.mk _ (Quotient.out l) from (Quotient.out_eq l).symm]
  simpa [joinLine] using heq.symm

private lemma affinePt_ne_of_ne {F : Type*} [Field F] {x₁ y₁ x₂ y₂ : F}
    (h : ¬ (x₁ = x₂ ∧ y₁ = y₂)) : affinePt x₁ y₁ ≠ affinePt x₂ y₂ := by
  intro heq
  exact h (affinePt_injective_aux heq)

private lemma projPt100_ne_affine {F : Type*} [Field F] (x y : F) :
    projPt100 F ≠ affinePt x y := by
  intro h
  rw [projPt100_eq_mk, affinePt_eq_mk, projPoint_mk_eq] at h
  obtain ⟨c, hc⟩ := h
  have h2 := congrFun hc 2
  simp [smul_eq_mul] at h2
  exact Units.ne_zero c h2.symm

private lemma join_same_row_hits_100 {F : Type*} [Field F] (x₁ x₂ b : F) (hne : x₁ ≠ x₂) :
    projIncident (projPt100 F)
      (joinLine (affinePt x₁ b) (affinePt x₂ b)
        (affinePt_ne_of_ne (by
          intro h; exact hne h.1))) := by
  let p := affinePt x₁ b
  let q := affinePt x₂ b
  have hpq : p ≠ q := affinePt_ne_of_ne (by intro h; exact hne h.1)
  have hdot : dot3 ![1, 0, 0] (cross3 (Quotient.out p).1 (Quotient.out q).1) = 0 := by
    -- both outs are scalar multiples of the affine representatives, so their cross
    -- is a scalar times the standard cross, whose first coordinate vanishes
    obtain ⟨c, hc⟩ := (projPoint_mk_eq (Quotient.out p) ⟨![x₁, b, 1], affine_vec_ne x₁ b⟩).mp
      (by simp [p, affinePt, Quotient.out_eq])
    obtain ⟨d, hd⟩ := (projPoint_mk_eq (Quotient.out q) ⟨![x₂, b, 1], affine_vec_ne x₂ b⟩).mp
      (by simp [q, affinePt, Quotient.out_eq])
    have hcross :
        cross3 (Quotient.out p).1 (Quotient.out q).1 =
          ((c : F) * (d : F)) • cross3 ![x₁, b, 1] ![x₂, b, 1] := by
      rw [hc, hd]
      ext i
      fin_cases i <;> simp [cross3_coord0, cross3_coord1, cross3_coord2, smul_eq_mul] <;> ring
    rw [hcross, dot3_expand]
    simp [cross3_coord0, cross3_coord1, cross3_coord2, smul_eq_mul]
  rw [projPt100_eq_mk]
  unfold joinLine
  rw [projIncident_mk_mk]
  exact hdot

theorem nonhoriz_line_at_most_one_on_row :
    ∀ {F : Type} [Field F] (l : Specs.MainStatement.ProjLine F) (x₁ x₂ b : F),
      ¬ Specs.MainStatement.projIncident (projPt100 F) l →
      Specs.MainStatement.projIncident (affinePt x₁ b) l →
      Specs.MainStatement.projIncident (affinePt x₂ b) l →
      x₁ = x₂ := by
  intro F _ l x₁ x₂ b hnh h₁ h₂
  by_contra hne
  have hpq : affinePt x₁ b ≠ affinePt x₂ b := affinePt_ne_of_ne (by intro h; exact hne h.1)
  have hl : l = joinLine (affinePt x₁ b) (affinePt x₂ b) hpq :=
    line_eq_of_two_points _ _ hpq l h₁ h₂
  have hhit := join_same_row_hits_100 x₁ x₂ b hne
  rw [← hl] at hhit
  exact hnh hhit

theorem nonhoriz_line_two_points_unique :
    ∀ {F : Type} [Field F] (l₁ l₂ : Specs.MainStatement.ProjLine F) (x₀ x₁ : F),
      Specs.MainStatement.projIncident (affinePt x₀ 0) l₁ →
      Specs.MainStatement.projIncident (affinePt x₁ 1) l₁ →
      Specs.MainStatement.projIncident (affinePt x₀ 0) l₂ →
      Specs.MainStatement.projIncident (affinePt x₁ 1) l₂ →
      l₁ = l₂ := by
  intro F _ l₁ l₂ x₀ x₁ h10 h11 h20 h21
  have hpq : affinePt x₀ 0 ≠ affinePt x₁ 1 := by
    intro h
    exact zero_ne_one (affinePt_injective_aux h).2
  have h1 := line_eq_of_two_points (affinePt x₀ 0) (affinePt x₁ 1) hpq l₁ h10 h11
  have h2 := line_eq_of_two_points (affinePt x₀ 0) (affinePt x₁ 1) hpq l₂ h20 h21
  exact h1.trans h2.symm

theorem affinePt_at_most_one_horiz_line :
    ∀ {F : Type} [Field F] (l₁ l₂ : Specs.MainStatement.ProjLine F) (x y : F),
      Specs.MainStatement.projIncident (projPt100 F) l₁ →
      Specs.MainStatement.projIncident (projPt100 F) l₂ →
      Specs.MainStatement.projIncident (affinePt x y) l₁ →
      Specs.MainStatement.projIncident (affinePt x y) l₂ →
      l₁ = l₂ := by
  intro F _ l₁ l₂ x y h100₁ h100₂ h₁ h₂
  have hpq : projPt100 F ≠ affinePt x y := projPt100_ne_affine x y
  have h1 := line_eq_of_two_points (projPt100 F) (affinePt x y) hpq l₁ h100₁ h₁
  have h2 := line_eq_of_two_points (projPt100 F) (affinePt x y) hpq l₂ h100₂ h₂
  exact h1.trans h2.symm

theorem nonhoriz_line_collinear_formula :
    ∀ {F : Type} [Field F] (l : Specs.MainStatement.ProjLine F) (x₀ x₁ x t : F),
      ¬ Specs.MainStatement.projIncident (projPt100 F) l →
      Specs.MainStatement.projIncident (affinePt x₀ 0) l →
      Specs.MainStatement.projIncident (affinePt x₁ 1) l →
      Specs.MainStatement.projIncident (affinePt x t) l →
      x = (1 - t) * x₀ + t * x₁ := by
  intro F _ l x₀ x₁ x t hnh h₀ h₁ ht
  let r := (Quotient.out l).1
  have hr0 : r 0 ≠ 0 := by
    intro hz
    apply hnh
    rw [projPt100_eq_mk, projIncident_vec_out ![1, 0, 0] std100_ne, dot3_expand]
    simp [r, hz, mul_zero, zero_mul, add_zero, one_mul]
  have hd0 : r 0 * x₀ + r 2 = 0 := by
    have h := (projIncident_vec_out ![x₀, 0, 1] (affine_vec_ne _ _) l).mp (by
      rw [affinePt_eq_mk] at h₀; exact h₀)
    rw [dot3_expand] at h
    simpa [mul_comm, mul_zero, add_zero, one_mul] using h
  have hd1 : r 0 * x₁ + r 1 + r 2 = 0 := by
    have h := (projIncident_vec_out ![x₁, 1, 1] (affine_vec_ne _ _) l).mp (by
      rw [affinePt_eq_mk] at h₁; exact h₁)
    rw [dot3_expand] at h
    simpa [mul_comm, one_mul] using h
  have hdt : r 0 * x + r 1 * t + r 2 = 0 := by
    have h := (projIncident_vec_out ![x, t, 1] (affine_vec_ne _ _) l).mp (by
      rw [affinePt_eq_mk] at ht; exact ht)
    rw [dot3_expand] at h
    simpa [mul_comm, one_mul] using h
  have hmul : r 0 * (x - ((1 - t) * x₀ + t * x₁)) = 0 := by
    linear_combination hdt - (1 - t) * hd0 - t * hd1
  have hdiff : x - ((1 - t) * x₀ + t * x₁) = 0 := (mul_eq_zero.mp hmul).resolve_left hr0
  exact eq_of_sub_eq_zero hdiff

/-! Projective maps induced by linear automorphisms. -/

private def nonzeroApply {F : Type*} [Field F] (e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F))
    (v : NonzeroVec3 F) : NonzeroVec3 F :=
  ⟨e v.1, by
    intro h
    apply v.2
    have h' : e.symm (e v.1) = e.symm 0 := congrArg e.symm h
    simpa using h'⟩

private def projMap {F : Type*} [Field F] (e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) :
    ProjPoint F → ProjPoint F :=
  Quotient.lift (fun v : NonzeroVec3 F => Quotient.mk (dilationSetoid F) (nonzeroApply e v)) <| by
    intro a b hab
    rcases hab with ⟨c, hc⟩
    apply Quotient.sound
    refine ⟨c, ?_⟩
    simp only [nonzeroApply]
    rw [hc, map_smul]

private lemma projMap_mk {F : Type*} [Field F] (e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F))
    (v : NonzeroVec3 F) :
    projMap e (Quotient.mk (dilationSetoid F) v) =
      Quotient.mk (dilationSetoid F) (nonzeroApply e v) :=
  rfl

private def projEquiv {F : Type*} [Field F] (e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) :
    ProjPoint F ≃ ProjPoint F where
  toFun := projMap e
  invFun := projMap e.symm
  left_inv p := by
    induction p using Quotient.inductionOn with
    | h v =>
      apply Quotient.sound
      refine ⟨(1 : Fˣ), ?_⟩
      simp [projMap_mk, nonzeroApply]
  right_inv p := by
    induction p using Quotient.inductionOn with
    | h v =>
      apply Quotient.sound
      refine ⟨(1 : Fˣ), ?_⟩
      simp [projMap_mk, nonzeroApply]

private lemma projIncident_projEquiv {F : Type*} [Field F]
    (e d : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F))
    (hdot : ∀ v w : Fin 3 → F, dot3 (e v) (d w) = dot3 v w)
    (p : ProjPoint F) (l : ProjLine F) :
    projIncident (projEquiv e p) (projEquiv d l) ↔ projIncident p l := by
  induction p using Quotient.inductionOn with
  | h v =>
    induction l using Quotient.inductionOn with
    | h w =>
      rw [show (projEquiv e (Quotient.mk _ v)) = Quotient.mk _ (nonzeroApply e v) from projMap_mk e v,
          show (projEquiv d (Quotient.mk _ w)) = Quotient.mk _ (nonzeroApply d w) from projMap_mk d w]
      rw [projIncident_mk_mk, projIncident_mk_mk]
      simp only [nonzeroApply]
      rw [hdot]

private def rescaleLin {F : Type*} [Field F] (b δ : F) (hδ : δ ≠ 0) :
    (Fin 3 → F) ≃ₗ[F] (Fin 3 → F) where
  toFun v := ![v 0, δ⁻¹ * v 1 - (b * δ⁻¹) * v 2, v 2]
  invFun v := ![v 0, δ * v 1 + b * v 2, v 2]
  left_inv v := by
    ext i
    fin_cases i <;> simp <;> field_simp [hδ] <;> ring
  right_inv v := by
    ext i
    fin_cases i <;> simp <;> field_simp [hδ] <;> ring
  map_add' v w := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c v := by
    ext i
    fin_cases i <;> simp [smul_eq_mul] <;> ring

private def rescaleDual {F : Type*} [Field F] (b δ : F) (hδ : δ ≠ 0) :
    (Fin 3 → F) ≃ₗ[F] (Fin 3 → F) where
  toFun v := ![v 0, δ * v 1, b * v 1 + v 2]
  invFun v := ![v 0, δ⁻¹ * v 1, v 2 - b * δ⁻¹ * v 1]
  left_inv v := by
    ext i
    fin_cases i <;> simp <;> field_simp [hδ] <;> ring
  right_inv v := by
    ext i
    fin_cases i <;> simp <;> field_simp [hδ] <;> ring
  map_add' v w := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c v := by
    ext i
    fin_cases i <;> simp [smul_eq_mul] <;> ring

private lemma rescale_dot {F : Type*} [Field F] (b δ : F) (hδ : δ ≠ 0) (v w : Fin 3 → F) :
    dot3 (rescaleLin b δ hδ v) (rescaleDual b δ hδ w) = dot3 v w := by
  rw [dot3_expand, dot3_expand]
  simp [rescaleLin, rescaleDual]
  field_simp [hδ]
  ring

private lemma projMap_rescale_100 {F : Type*} [Field F] (b δ : F) (hδ : δ ≠ 0) :
    projEquiv (rescaleLin b δ hδ) (projPt100 F) = projPt100 F := by
  apply Quotient.sound
  refine ⟨(1 : Fˣ), ?_⟩
  simp [projPt100, projMap_mk, nonzeroApply, rescaleLin]

private lemma projMap_rescale_010 {F : Type*} [Field F] (b δ : F) (hδ : δ ≠ 0) :
    projEquiv (rescaleLin b δ hδ) (projPt010 F) = projPt010 F := by
  apply Quotient.sound
  refine ⟨Units.mk0 δ⁻¹ (inv_ne_zero hδ), ?_⟩
  ext i
  fin_cases i <;> simp [projPt010, projMap_mk, nonzeroApply, rescaleLin, smul_eq_mul, Units.val_mk0]

private lemma projMap_rescale_affine {F : Type*} [Field F] (b δ : F) (hδ : δ ≠ 0) (x y : F) :
    projEquiv (rescaleLin b δ hδ) (affinePt x y) = affinePt x ((y - b) / δ) := by
  apply Quotient.sound
  refine ⟨(1 : Fˣ), ?_⟩
  ext i
  fin_cases i <;> simp [affinePt, projMap_mk, nonzeroApply, rescaleLin, div_eq_mul_inv] <;> ring

theorem affine_vertical_rescale :
    ∀ {F : Type} [Field F] (b b' : F), b ≠ b' →
      ∃ (τ_P : Specs.MainStatement.ProjPoint F ≃ Specs.MainStatement.ProjPoint F)
        (τ_L : Specs.MainStatement.ProjLine F ≃ Specs.MainStatement.ProjLine F),
        (∀ p l, Specs.MainStatement.projIncident (τ_P p) (τ_L l) ↔
          Specs.MainStatement.projIncident p l) ∧
        τ_P (projPt100 F) = projPt100 F ∧
        τ_P (projPt010 F) = projPt010 F ∧
        (∀ x y : F, τ_P (affinePt x y) = affinePt x ((y - b) / (b' - b))) := by
  intro F _ b b' hbb
  let δ := b' - b
  have hδ : δ ≠ 0 := sub_ne_zero.mpr hbb.symm
  refine ⟨projEquiv (rescaleLin b δ hδ), projEquiv (rescaleDual b δ hδ), ?_, ?_, ?_, ?_⟩
  · intro p l
    exact projIncident_projEquiv _ _ (rescale_dot b δ hδ) p l
  · exact projMap_rescale_100 b δ hδ
  · exact projMap_rescale_010 b δ hδ
  · intro x y
    simpa [δ] using projMap_rescale_affine b δ hδ x y

/-! Linear normalization sending two projective points to the standard frame. -/

private def matOf {F : Type*} [Field F] (e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) :
    Matrix (Fin 3) (Fin 3) F :=
  LinearMap.toMatrix (Pi.basisFun F (Fin 3)) (Pi.basisFun F (Fin 3)) e.toLinearMap

private lemma matOf_mulVec {F : Type*} [Field F] (e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F))
    (v : Fin 3 → F) : (matOf e).mulVec v = e v := by
  have h := LinearMap.toMatrix_mulVec_repr (Pi.basisFun F (Fin 3)) (Pi.basisFun F (Fin 3))
    e.toLinearMap v
  have hv : (Pi.basisFun F (Fin 3)).repr v = v := by
    ext i; simp [Pi.basisFun_repr]
  have he : (Pi.basisFun F (Fin 3)).repr (e v) = e v := by
    ext i; simp [Pi.basisFun_repr]
  simpa [matOf, hv, he] using h

private lemma matOf_comp {F : Type*} [Field F]
    (e₁ e₂ : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) :
    matOf (e₁.trans e₂) = matOf e₂ * matOf e₁ := by
  simpa [matOf] using
    (LinearMap.toMatrix_comp (Pi.basisFun F (Fin 3)) (Pi.basisFun F (Fin 3)) (Pi.basisFun F (Fin 3))
      e₂.toLinearMap e₁.toLinearMap)

private lemma matOf_refl {F : Type*} [Field F] :
    matOf (LinearEquiv.refl F (Fin 3 → F)) = 1 := by
  simp [matOf, LinearMap.toMatrix_id]

private lemma matOf_symm_mul {F : Type*} [Field F] (e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) :
    matOf e.symm * matOf e = 1 :=
  (by simpa [matOf_refl] using matOf_comp e e.symm : 1 = matOf e.symm * matOf e).symm

private lemma matOf_mul_symm {F : Type*} [Field F] (e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) :
    matOf e * matOf e.symm = 1 :=
  (by simpa [matOf_refl] using matOf_comp e.symm e : 1 = matOf e * matOf e.symm).symm

private def dualOf {F : Type*} [Field F] (e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) :
    (Fin 3 → F) ≃ₗ[F] (Fin 3 → F) :=
  LinearEquiv.ofLinear
    (Matrix.mulVecLin (matOf e.symm).transpose)
    (Matrix.mulVecLin (matOf e).transpose)
    (by
      apply LinearMap.ext
      intro v
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.mulVecLin_apply]
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, matOf_mul_symm, Matrix.transpose_one,
        Matrix.one_mulVec])
    (by
      apply LinearMap.ext
      intro v
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.mulVecLin_apply]
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, matOf_symm_mul, Matrix.transpose_one,
        Matrix.one_mulVec])

private lemma dot3_eq_dotProduct {F : Type*} [Field F] (a b : Fin 3 → F) :
    dot3 a b = a ⬝ᵥ b := by
  simp [dot3, dotProduct, Fin.sum_univ_three]

private lemma mulVec_dot {F : Type*} [Field F] (M : Matrix (Fin 3) (Fin 3) F) (x y : Fin 3 → F) :
    M.mulVec x ⬝ᵥ y = x ⬝ᵥ M.transpose.mulVec y := by
  rw [Matrix.dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, Matrix.dotProduct_comm]

private lemma dualOf_apply {F : Type*} [Field F] (e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F))
    (w : Fin 3 → F) : dualOf e w = (matOf e.symm).transpose.mulVec w := by
  simp only [dualOf, LinearEquiv.ofLinear_apply, Matrix.mulVecLin_apply,
    Matrix.mulVec_transpose]

private lemma dual_dot {F : Type*} [Field F] (e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F))
    (v w : Fin 3 → F) : dot3 (e v) (dualOf e w) = dot3 v w := by
  rw [dot3_eq_dotProduct, dot3_eq_dotProduct, ← matOf_mulVec e v, dualOf_apply]
  rw [mulVec_dot, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, matOf_symm_mul,
    Matrix.transpose_one, Matrix.one_mulVec]

private lemma indep_pair {F : Type*} [Field F] (v0 v1 : Fin 3 → F) (hv0 : v0 ≠ 0)
    (h : ∀ c : F, v1 ≠ c • v0) : LinearIndependent F ![v0, v1] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hsum : g 0 • v0 + g 1 • v1 = 0 := by
    rw [Fin.sum_univ_two] at hg
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using hg
  have hg1 : g 1 = 0 := by
    by_contra h1
    have hv1 : v1 = (-((g 1)⁻¹ * g 0)) • v0 := by
      have hneg : g 1 • v1 = -(g 0 • v0) := by
        rw [eq_neg_iff_add_eq_zero]
        simpa [add_comm] using hsum
      calc
        v1 = (g 1)⁻¹ • (g 1 • v1) := by rw [inv_smul_smul₀ h1]
        _ = (g 1)⁻¹ • -(g 0 • v0) := by rw [hneg]
        _ = -((g 1)⁻¹ • (g 0 • v0)) := by rw [smul_neg]
        _ = -(((g 1)⁻¹ * g 0) • v0) := by rw [smul_smul]
        _ = (-((g 1)⁻¹ * g 0)) • v0 := by rw [neg_smul]
    exact h _ hv1
  have hg0 : g 0 = 0 := by
    have : g 0 • v0 = 0 := by simpa [hg1] using hsum
    rcases smul_eq_zero.mp this with h0 | hv
    · exact h0
    · exact (hv0 hv).elim
  fin_cases i <;> assumption

private lemma mem_span_pair {F : Type*} [Field F] {v0 v1 v : Fin 3 → F} {a b : F}
    (h : v = a • v0 + b • v1) : v ∈ Submodule.span F (Set.range ![v0, v1]) := by
  rw [h]
  exact Submodule.add_mem _ (Submodule.smul_mem _ a (Submodule.subset_span ⟨0, by simp⟩))
    (Submodule.smul_mem _ b (Submodule.subset_span ⟨1, by simp⟩))

private lemma exists_outside {F : Type*} [Field F] (v0 v1 : Fin 3 → F)
    (hind : LinearIndependent F ![v0, v1]) :
    ∃ v2 : Fin 3 → F, v2 ∉ Submodule.span F (Set.range ![v0, v1]) := by
  by_contra h
  push_neg at h
  have hspan : Submodule.span F (Set.range ![v0, v1]) = ⊤ := (Submodule.eq_top_iff').2 h
  have h2 : Set.finrank F (Set.range ![v0, v1]) = 2 := by
    have hc := (linearIndependent_iff_card_eq_finrank_span (b := ![v0, v1])).mp hind
    simp only [Fintype.card_fin] at hc
    exact hc.symm
  have h3 : Set.finrank F (Set.range ![v0, v1]) = 3 := by
    rw [Set.finrank, hspan, finrank_top, Module.finrank_fin_fun]
  omega

private lemma indep_triple {F : Type*} [Field F] (v0 v1 v2 : Fin 3 → F)
    (hind : LinearIndependent F ![v0, v1])
    (hv2 : v2 ∉ Submodule.span F (Set.range ![v0, v1])) :
    LinearIndependent F ![v0, v1, v2] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hsum : g 0 • v0 + g 1 • v1 + g 2 • v2 = 0 := by
    rw [Fin.sum_univ_three] at hg
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] using hg
  have hg2 : g 2 = 0 := by
    by_contra hnz
    have hv2eq : v2 = (-((g 2)⁻¹ * g 0)) • v0 + (-((g 2)⁻¹ * g 1)) • v1 := by
      have hneg : g 2 • v2 = -(g 0 • v0 + g 1 • v1) := by
        rw [eq_neg_iff_add_eq_zero]
        simpa [add_assoc, add_comm, add_left_comm] using hsum
      calc
        v2 = (g 2)⁻¹ • (g 2 • v2) := by rw [inv_smul_smul₀ hnz]
        _ = (g 2)⁻¹ • -(g 0 • v0 + g 1 • v1) := by rw [hneg]
        _ = -((g 2)⁻¹ • (g 0 • v0 + g 1 • v1)) := by rw [smul_neg]
        _ = -((g 2)⁻¹ • (g 0 • v0) + (g 2)⁻¹ • (g 1 • v1)) := by rw [smul_add]
        _ = -(((g 2)⁻¹ * g 0) • v0 + ((g 2)⁻¹ * g 1) • v1) := by rw [smul_smul, smul_smul]
        _ = (-((g 2)⁻¹ * g 0)) • v0 + (-((g 2)⁻¹ * g 1)) • v1 := by
            rw [neg_add, neg_smul, neg_smul]
    exact hv2 (mem_span_pair hv2eq)
  have hcoeff :=
    (Fintype.linearIndependent_iff.mp hind) (fun j : Fin 2 => ![g 0, g 1] j) ?_
  · fin_cases i
    · simpa using hcoeff 0
    · simpa using hcoeff 1
    · exact hg2
  · rw [Fin.sum_univ_two]
    simpa [hg2, Matrix.cons_val_zero, Matrix.cons_val_one] using hsum

private lemma rep_not_smul {F : Type*} [Field F] {p q : ProjPoint F} (hpq : p ≠ q) :
    ∀ c : F, (Quotient.out q).1 ≠ c • (Quotient.out p).1 := by
  intro c hc
  apply hpq
  by_cases hc0 : c = 0
  · have : (Quotient.out q).1 = 0 := by simpa [hc0] using hc
    exact ((Quotient.out q).2 this).elim
  · have h := (projPoint_mk_eq (Quotient.out q) (Quotient.out p)).mpr
      ⟨Units.mk0 c hc0, hc⟩
    simpa [Quotient.out_eq] using h.symm

private lemma stdVec0 {F : Type*} [Field F] : Pi.basisFun F (Fin 3) 0 = ![1, 0, 0] := by
  ext i
  fin_cases i <;> simp [Pi.basisFun_apply, Pi.single_eq_same, Pi.single_eq_of_ne]

private lemma stdVec1 {F : Type*} [Field F] : Pi.basisFun F (Fin 3) 1 = ![0, 1, 0] := by
  ext i
  fin_cases i <;> simp [Pi.basisFun_apply, Pi.single_eq_same, Pi.single_eq_of_ne]

private def horizY {F : Type*} [Field F] (l : ProjLine F) : F :=
  - (Quotient.out l).1 2 / (Quotient.out l).1 1

private def vertX {F : Type*} [Field F] (l : ProjLine F) : F :=
  - (Quotient.out l).1 2 / (Quotient.out l).1 0

private lemma out_horiz_props {F : Type*} [Field F] (l : ProjLine F)
    (h100 : projIncident (projPt100 F) l) (hn010 : ¬ projIncident (projPt010 F) l) :
    (Quotient.out l).1 0 = 0 ∧ (Quotient.out l).1 1 ≠ 0 := by
  have h0 : dot3 ![1, 0, 0] (Quotient.out l).1 = 0 :=
    (projIncident_vec_out _ std100_ne l).mp (by rw [projPt100_eq_mk] at h100; exact h100)
  have h1 : dot3 ![0, 1, 0] (Quotient.out l).1 ≠ 0 := by
    intro hz
    apply hn010
    rw [projPt010_eq_mk, projIncident_vec_out _ std010_ne]
    simpa using hz
  rw [dot3_expand] at h0 h1
  simp at h0 h1
  exact ⟨h0, h1⟩

private lemma out_vert_props {F : Type*} [Field F] (l : ProjLine F)
    (h010 : projIncident (projPt010 F) l) (hn100 : ¬ projIncident (projPt100 F) l) :
    (Quotient.out l).1 1 = 0 ∧ (Quotient.out l).1 0 ≠ 0 := by
  have h1 : dot3 ![0, 1, 0] (Quotient.out l).1 = 0 :=
    (projIncident_vec_out _ std010_ne l).mp (by rw [projPt010_eq_mk] at h010; exact h010)
  have h0 : dot3 ![1, 0, 0] (Quotient.out l).1 ≠ 0 := by
    intro hz
    apply hn100
    rw [projPt100_eq_mk, projIncident_vec_out _ std100_ne]
    simpa using hz
  rw [dot3_expand] at h0 h1
  simp at h0 h1
  exact ⟨h1, h0⟩

private lemma affine_y_horiz {F : Type*} [Field F] (l : ProjLine F) (x y : F)
    (h100 : projIncident (projPt100 F) l) (hn010 : ¬ projIncident (projPt010 F) l)
    (hinc : projIncident (affinePt x y) l) : y = horizY l := by
  obtain ⟨hr0, hr1⟩ := out_horiz_props l h100 hn010
  have hd := (projIncident_vec_out ![x, y, 1] (affine_vec_ne _ _) l).mp (by
    rw [affinePt_eq_mk] at hinc; exact hinc)
  rw [dot3_expand] at hd
  have hr2 : (Quotient.out l).1 1 * y + (Quotient.out l).1 2 = 0 := by
    simpa [hr0, mul_comm, one_mul, mul_zero, add_zero] using hd
  have hy : y * (Quotient.out l).1 1 = - (Quotient.out l).1 2 := by
    have h' : (Quotient.out l).1 1 * y = - (Quotient.out l).1 2 := eq_neg_of_add_eq_zero_left hr2
    simpa [mul_comm] using h'
  simp only [horizY]
  field_simp [hr1]
  linear_combination hy

private lemma affine_x_vert {F : Type*} [Field F] (l : ProjLine F) (x y : F)
    (h010 : projIncident (projPt010 F) l) (hn100 : ¬ projIncident (projPt100 F) l)
    (hinc : projIncident (affinePt x y) l) : x = vertX l := by
  obtain ⟨hr1, hr0⟩ := out_vert_props l h010 hn100
  have hd := (projIncident_vec_out ![x, y, 1] (affine_vec_ne _ _) l).mp (by
    rw [affinePt_eq_mk] at hinc; exact hinc)
  rw [dot3_expand] at hd
  have hr2 : (Quotient.out l).1 0 * x + (Quotient.out l).1 2 = 0 := by
    simpa [hr1, mul_comm, one_mul, mul_zero, add_zero] using hd
  have hx : x * (Quotient.out l).1 0 = - (Quotient.out l).1 2 := by
    have h' : (Quotient.out l).1 0 * x = - (Quotient.out l).1 2 := eq_neg_of_add_eq_zero_left hr2
    simpa [mul_comm] using h'
  simp only [vertX]
  field_simp [hr0]
  linear_combination hx

private def infiniteLine (F : Type*) [Field F] : ProjLine F :=
  Quotient.mk (dilationSetoid F) ⟨![0, 0, 1], std001_ne⟩

private lemma not_affine_on_infinite {F : Type*} [Field F] (x y : F) :
    ¬ projIncident (affinePt x y) (infiniteLine F) := by
  rw [affinePt_eq_mk]
  unfold infiniteLine
  rw [projIncident_mk_mk, dot3_expand]
  simp

private lemma affine_of_not_infinite {F : Type*} [Field F] (p : ProjPoint F)
    (h : ¬ projIncident p (infiniteLine F)) : ∃ x y : F, p = affinePt x y := by
  set v : Fin 3 → F := (Quotient.out p).1 with hv
  have hv2 : v 2 ≠ 0 := by
    intro hz
    apply h
    rw [show p = Quotient.mk _ (Quotient.out p) from (Quotient.out_eq p).symm]
    unfold infiniteLine
    rw [projIncident_mk_mk, dot3_expand]
    simp [← hv, hz]
  refine ⟨v 0 / v 2, v 1 / v 2, ?_⟩
  rw [show p = Quotient.mk _ (Quotient.out p) from (Quotient.out_eq p).symm, affinePt_eq_mk,
    projPoint_mk_eq]
  simp only [← hv]
  refine ⟨Units.mk0 (v 2) hv2, ?_⟩
  ext i
  fin_cases i
  · simp only [Pi.smul_apply, smul_eq_mul, Units.val_mk0, div_eq_mul_inv]
    field_simp [hv2]
  · simp only [Pi.smul_apply, smul_eq_mul, Units.val_mk0, div_eq_mul_inv]
    field_simp [hv2]
  · have hidx : (⟨2, by decide⟩ : Fin 3) = 2 := by decide
    simp only [Pi.smul_apply, smul_eq_mul, Units.val_mk0, div_eq_mul_inv, hidx]
    field_simp [hv2]

private lemma card_erase_ge {α : Type*} [DecidableEq α] {s : Finset α} {a : α} {m : ℕ}
    (h : m ≤ s.card) : m - 1 ≤ (s.erase a).card := by
  by_cases ha : a ∈ s
  · rw [Finset.card_erase_of_mem ha]
    exact Nat.sub_le_sub_right h 1
  · rw [Finset.erase_eq_of_not_mem ha]
    exact le_trans (Nat.sub_le m 1) h

private lemma bush_private_card {F : Type*} [Field F] [DecidableEq F]
    (P' : Finset (ProjPoint F)) (L0 : Finset (ProjLine F)) (pStar : ProjPoint F) (m_L : ℕ)
    (_hL : ∀ l ∈ L0, projIncident pStar l)
    (hcard : ∀ l ∈ L0, m_L ≤ (P'.filter fun p => projIncident p l).card)
    (hunique : ∀ l₁ ∈ L0, ∀ l₂ ∈ L0, l₁ ≠ l₂ →
      ∀ p, projIncident p l₁ → projIncident p l₂ → p = pStar) :
    (m_L - 1) * L0.card ≤ P'.card := by
  classical
  let priv : ProjLine F → Finset (ProjPoint F) :=
    fun l => (P'.filter fun p => projIncident p l).erase pStar
  have hdisj : ∀ x ∈ L0, ∀ y ∈ L0, x ≠ y → Disjoint (priv x) (priv y) := by
    intro l₁ hl₁ l₂ hl₂ hne
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have hp₁i : projIncident p l₁ := by
      have := Finset.mem_of_mem_erase hp₁
      exact (Finset.mem_filter.mp this).2
    have hp₂i : projIncident p l₂ := by
      have := Finset.mem_of_mem_erase hp₂
      exact (Finset.mem_filter.mp this).2
    have hpne : p ≠ pStar := by
      intro h
      have : p ∉ (P'.filter fun q => projIncident q l₁).erase pStar := by
        simpa [h] using Finset.not_mem_erase pStar (P'.filter fun q => projIncident q l₁)
      exact this hp₁
    exact hne (by
      have := hunique l₁ hl₁ l₂ hl₂ hne p hp₁i hp₂i
      exact (hpne this).elim)
  have hsum : ∑ l ∈ L0, (priv l).card = (L0.biUnion priv).card :=
    (Finset.card_biUnion hdisj).symm
  have hsub : L0.biUnion priv ⊆ P' := by
    intro p hp
    simp only [Finset.mem_biUnion] at hp
    obtain ⟨l, hl, hp⟩ := hp
    exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).1
  have hge : ∀ l ∈ L0, m_L - 1 ≤ (priv l).card := fun l hl => card_erase_ge (hcard l hl)
  have hconst : ∑ l ∈ L0, (m_L - 1) ≤ ∑ l ∈ L0, (priv l).card :=
    Finset.sum_le_sum hge
  have hmul : (m_L - 1) * L0.card ≤ ∑ l ∈ L0, (priv l).card := by
    have hthis : ∑ l ∈ L0, (m_L - 1) = L0.card * (m_L - 1) := by
      simp [Finset.sum_const, smul_eq_mul]
    rw [Nat.mul_comm, ← hthis]
    exact hconst
  exact le_trans hmul (by rw [hsum]; exact Finset.card_le_card hsub)

private lemma projEquiv_out {F : Type*} [Field F]
    (e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) (p : ProjPoint F)
    {w : Fin 3 → F} (hw : w ≠ 0) (h : e (Quotient.out p).1 = w) :
    projEquiv e p = Quotient.mk (dilationSetoid F) ⟨w, hw⟩ := by
  rw [show p = Quotient.mk (dilationSetoid F) (Quotient.out p) from (Quotient.out_eq p).symm]
  show projMap e (Quotient.mk _ (Quotient.out p)) = _
  rw [projMap_mk]
  apply Quotient.sound
  refine ⟨(1 : Fˣ), ?_⟩
  ext i
  simp [nonzeroApply, h]

private lemma projPt100_ne_projPt010 {F : Type*} [Field F] : projPt100 F ≠ projPt010 F := by
  intro h
  rw [projPt100_eq_mk, projPt010_eq_mk] at h
  obtain ⟨c, hc⟩ := (projPoint_mk_eq _ _).mp h
  have h0 := congrFun hc 0
  simp [Pi.smul_apply, smul_eq_mul] at h0

private lemma join_100_010 {F : Type*} [Field F] :
    joinLine (projPt100 F) (projPt010 F) projPt100_ne_projPt010 = infiniteLine F := by
  symm
  exact line_eq_of_two_points (projPt100 F) (projPt010 F) projPt100_ne_projPt010 (infiniteLine F)
    (by rw [projPt100_eq_mk]; unfold infiniteLine; rw [projIncident_mk_mk, dot3_expand]; simp)
    (by rw [projPt010_eq_mk]; unfold infiniteLine; rw [projIncident_mk_mk, dot3_expand]; simp)

private lemma incident_join_left {F : Type*} [Field F] (p q : ProjPoint F) (hpq : p ≠ q) :
    projIncident p (joinLine p q hpq) := by
  suffices projIncident (Quotient.mk _ (Quotient.out p)) (joinLine p q hpq) by
    simpa [Quotient.out_eq] using this
  unfold joinLine
  rw [projIncident_mk_mk, dot_cross_left]

private lemma incident_join_right {F : Type*} [Field F] (p q : ProjPoint F) (hpq : p ≠ q) :
    projIncident q (joinLine p q hpq) := by
  suffices projIncident (Quotient.mk _ (Quotient.out q)) (joinLine p q hpq) by
    simpa [Quotient.out_eq] using this
  unfold joinLine
  rw [projIncident_mk_mk, dot_cross_right]

private lemma send_to_std {F : Type*} [Field F] (p q : ProjPoint F) (hpq : p ≠ q) :
    ∃ e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F),
      projEquiv e p = projPt100 F ∧ projEquiv e q = projPt010 F := by
  let v0 : Fin 3 → F := (Quotient.out p).1
  let v1 : Fin 3 → F := (Quotient.out q).1
  have hv0 : v0 ≠ 0 := (Quotient.out p).2
  have hind : LinearIndependent F ![v0, v1] :=
    indep_pair v0 v1 hv0 (fun c hc => rep_not_smul hpq c hc)
  obtain ⟨v2, hv2⟩ := exists_outside v0 v1 hind
  have hind3 : LinearIndependent F ![v0, v1, v2] := indep_triple v0 v1 v2 hind hv2
  have hcard : Fintype.card (Fin 3) = Module.finrank F (Fin 3 → F) := by
    simp [Fintype.card_fin, Module.finrank_fin_fun]
  let b : Basis (Fin 3) F (Fin 3 → F) :=
    basisOfLinearIndependentOfCardEqFinrank (b := ![v0, v1, v2]) hind3 hcard
  refine ⟨b.equiv (Pi.basisFun F (Fin 3)) (Equiv.refl (Fin 3)), ?_, ?_⟩
  · rw [projPt100_eq_mk]
    apply projEquiv_out _ _ std100_ne
    have hb0 : b 0 = v0 := by
      dsimp [b]
      exact Basis.mk_apply _ _ 0
    change (b.equiv (Pi.basisFun F (Fin 3)) (Equiv.refl (Fin 3))) v0 = ![1, 0, 0]
    rw [← hb0, Basis.equiv_apply, Equiv.refl_apply, stdVec0]
  · rw [projPt010_eq_mk]
    apply projEquiv_out _ _ std010_ne
    have hb1 : b 1 = v1 := by
      dsimp [b]
      exact Basis.mk_apply _ _ 1
    change (b.equiv (Pi.basisFun F (Fin 3)) (Equiv.refl (Fin 3))) v1 = ![0, 1, 0]
    rw [← hb1, Basis.equiv_apply, Equiv.refl_apply, stdVec1]

theorem proj_grid_from_two_bushes :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F]
      (P' : Finset (Specs.MainStatement.ProjPoint F))
      (L' : Finset (Specs.MainStatement.ProjLine F))
      (p₀ p₁ : Specs.MainStatement.ProjPoint F) (m_L M_L : ℕ),
      p₀ ≠ p₁ →
      (∀ l ∈ L', m_L ≤ (P'.filter fun p => Specs.MainStatement.projIncident p l).card) →
      (∀ l ∈ L', (P'.filter fun p => Specs.MainStatement.projIncident p l).card ≤ M_L) →
      ∃ (φ : Specs.MainStatement.ProjPoint F ≃ Specs.MainStatement.ProjPoint F)
        (ψ : Specs.MainStatement.ProjLine F ≃ Specs.MainStatement.ProjLine F)
        (A B : Finset F),
        (∀ p l, Specs.MainStatement.projIncident (φ p) (ψ l) ↔
          Specs.MainStatement.projIncident p l) ∧
        φ p₀ = projPt100 F ∧
        φ p₁ = projPt010 F ∧
        (m_L - 1) * A.card ≤ P'.card ∧
        (m_L - 1) * B.card ≤ P'.card ∧
        (P'.filter fun p =>
          (p ≠ p₀ ∧ ∃ l ∈ L', Specs.MainStatement.projIncident p l ∧
            Specs.MainStatement.projIncident p₀ l) ∧
          (p ≠ p₁ ∧ ∃ l ∈ L', Specs.MainStatement.projIncident p l ∧
            Specs.MainStatement.projIncident p₁ l)).card ≤
          M_L + (P'.filter fun p =>
            ∃ a ∈ A, ∃ b ∈ B, φ p = affinePt a b).card := by
  intro F _ _ _ P' L' p₀ p₁ m_L M_L hpq hmin hmax
  obtain ⟨e, he0, he1⟩ := send_to_std p₀ p₁ hpq
  let φ : ProjPoint F ≃ ProjPoint F := projEquiv e
  let ψ : ProjLine F ≃ ProjLine F := projEquiv (dualOf e)
  have hpres : ∀ p l, projIncident (φ p) (ψ l) ↔ projIncident p l :=
    fun p l => projIncident_projEquiv e (dualOf e) (dual_dot e) p l
  let J : ProjLine F := joinLine p₀ p₁ hpq
  have hJ0 : projIncident p₀ J := incident_join_left p₀ p₁ hpq
  have hJ1 : projIncident p₁ J := incident_join_right p₀ p₁ hpq
  have hψJ : ψ J = infiniteLine F := by
    have h0 : projIncident (projPt100 F) (ψ J) := by
      rw [← he0]
      exact (hpres p₀ J).mpr hJ0
    have h1 : projIncident (projPt010 F) (ψ J) := by
      rw [← he1]
      exact (hpres p₁ J).mpr hJ1
    exact (line_eq_of_two_points (projPt100 F) (projPt010 F) projPt100_ne_projPt010
      (ψ J) h0 h1).trans join_100_010
  let Lh := L'.filter fun l => projIncident p₀ l ∧ ¬ projIncident p₁ l
  let Lv := L'.filter fun l => projIncident p₁ l ∧ ¬ projIncident p₀ l
  let B : Finset F := Lh.image fun l => horizY (ψ l)
  let A : Finset F := Lv.image fun l => vertX (ψ l)
  have hBushH : (m_L - 1) * Lh.card ≤ P'.card :=
    bush_private_card P' Lh p₀ m_L
      (fun l hl => (Finset.mem_filter.mp hl).2.1)
      (fun l hl => hmin l (Finset.mem_filter.mp hl).1)
      (by
        intro l₁ hl₁ l₂ hl₂ hne p hp1 hp2
        by_contra hp
        have h1 : projIncident p₀ l₁ := (Finset.mem_filter.mp hl₁).2.1
        have h2 : projIncident p₀ l₂ := (Finset.mem_filter.mp hl₂).2.1
        have e1 := line_eq_of_two_points p₀ p (Ne.symm hp) l₁ h1 hp1
        have e2 := line_eq_of_two_points p₀ p (Ne.symm hp) l₂ h2 hp2
        exact hne (e1.trans e2.symm))
  have hBushV : (m_L - 1) * Lv.card ≤ P'.card :=
    bush_private_card P' Lv p₁ m_L
      (fun l hl => (Finset.mem_filter.mp hl).2.1)
      (fun l hl => hmin l (Finset.mem_filter.mp hl).1)
      (by
        intro l₁ hl₁ l₂ hl₂ hne p hp1 hp2
        by_contra hp
        have h1 : projIncident p₁ l₁ := (Finset.mem_filter.mp hl₁).2.1
        have h2 : projIncident p₁ l₂ := (Finset.mem_filter.mp hl₂).2.1
        have e1 := line_eq_of_two_points p₁ p (Ne.symm hp) l₁ h1 hp1
        have e2 := line_eq_of_two_points p₁ p (Ne.symm hp) l₂ h2 hp2
        exact hne (e1.trans e2.symm))
  have hA : (m_L - 1) * A.card ≤ P'.card :=
    le_trans (Nat.mul_le_mul_left _ (Finset.card_image_le (s := Lv) (f := fun l => vertX (ψ l))))
      hBushV
  have hB : (m_L - 1) * B.card ≤ P'.card :=
    le_trans (Nat.mul_le_mul_left _ (Finset.card_image_le (s := Lh) (f := fun l => horizY (ψ l))))
      hBushH
  let S := P'.filter fun p =>
    (p ≠ p₀ ∧ ∃ l ∈ L', projIncident p l ∧ projIncident p₀ l) ∧
    (p ≠ p₁ ∧ ∃ l ∈ L', projIncident p l ∧ projIncident p₁ l)
  let grid := P'.filter fun p => ∃ a ∈ A, ∃ b ∈ B, φ p = affinePt a b
  have hon : (S.filter fun p => projIncident p J).card ≤ M_L := by
    by_cases hJmem : J ∈ L'
    · refine le_trans (Finset.card_le_card ?_) (hmax J hJmem)
      intro p hp
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1,
        (Finset.mem_filter.mp hp).2⟩
    · rw [Finset.card_eq_zero.mpr ?_]
      · exact Nat.zero_le _
      · apply Finset.eq_empty_of_forall_not_mem
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpS, hinc⟩
        rcases Finset.mem_filter.mp hpS with ⟨_, hpred⟩
        rcases hpred.1 with ⟨hp0, ⟨l, hl, hpl, hp0l⟩⟩
        have hlJ : l = J :=
          (line_eq_of_two_points p₀ p (Ne.symm hp0) l hp0l hpl).trans
            (line_eq_of_two_points p₀ p (Ne.symm hp0) J hJ0 hinc).symm
        exact hJmem (hlJ ▸ hl)
  have hoff : (S.filter fun p => ¬ projIncident p J) ⊆ grid := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpS, hnot⟩
    rcases Finset.mem_filter.mp hpS with ⟨hpP, hpred⟩
    rcases hpred.1 with ⟨hp0, ⟨l0, hl0, hpl0, hp0l0⟩⟩
    rcases hpred.2 with ⟨hp1, ⟨l1, hl1, hpl1, hp1l1⟩⟩
    have hl0not : ¬ projIncident p₁ l0 := by
      intro h
      have hl0J : l0 = J := line_eq_of_two_points p₀ p₁ hpq l0 hp0l0 h
      exact hnot (by simpa [hl0J] using hpl0)
    have hl1not : ¬ projIncident p₀ l1 := by
      intro h
      have hl1J : l1 = J := line_eq_of_two_points p₀ p₁ hpq l1 h hp1l1
      exact hnot (by simpa [hl1J] using hpl1)
    have hl0h : l0 ∈ Lh := Finset.mem_filter.mpr ⟨hl0, hp0l0, hl0not⟩
    have hl1v : l1 ∈ Lv := Finset.mem_filter.mpr ⟨hl1, hp1l1, hl1not⟩
    have hnotInf : ¬ projIncident (φ p) (infiniteLine F) := by
      intro hinf
      have : projIncident p J := (hpres p J).mp (by simpa [hψJ] using hinf)
      exact hnot this
    obtain ⟨x, y, hxy⟩ := affine_of_not_infinite (φ p) hnotInf
    have h100 : projIncident (projPt100 F) (ψ l0) := by
      rw [← he0]
      exact (hpres p₀ l0).mpr hp0l0
    have hn010 : ¬ projIncident (projPt010 F) (ψ l0) := by
      intro h
      apply hl0not
      apply (hpres p₁ l0).mp
      rw [he1]
      exact h
    have h010 : projIncident (projPt010 F) (ψ l1) := by
      rw [← he1]
      exact (hpres p₁ l1).mpr hp1l1
    have hn100 : ¬ projIncident (projPt100 F) (ψ l1) := by
      intro h
      apply hl1not
      apply (hpres p₀ l1).mp
      rw [he0]
      exact h
    have hy : y = horizY (ψ l0) :=
      affine_y_horiz (ψ l0) x y h100 hn010 (by simpa [hxy] using (hpres p l0).mpr hpl0)
    have hx : x = vertX (ψ l1) :=
      affine_x_vert (ψ l1) x y h010 hn100 (by simpa [hxy] using (hpres p l1).mpr hpl1)
    have ha : x ∈ A := by
      rw [hx]
      exact Finset.mem_image.mpr ⟨l1, hl1v, rfl⟩
    have hb : y ∈ B := by
      rw [hy]
      exact Finset.mem_image.mpr ⟨l0, hl0h, rfl⟩
    exact Finset.mem_filter.mpr ⟨hpP, ⟨x, ha, y, hb, by simpa [hx, hy] using hxy⟩⟩
  have hsplit : S.card =
      (S.filter fun p => projIncident p J).card + (S.filter fun p => ¬ projIncident p J).card :=
    (Finset.filter_card_add_filter_neg_card_eq_card (s := S) (fun p => projIncident p J)).symm
  refine ⟨φ, ψ, A, B, hpres, he0, he1, hA, hB, ?_⟩
  rw [hsplit]
  exact add_le_add hon (Finset.card_le_card hoff)

end

end Impl.Incidence.ProjectiveGrid
