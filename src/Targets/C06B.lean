import BktEstimate.Specs.MainStatement
import Targets.C01
import Mathlib.Data.Fin.VecNotation
import BktEstimate.Impl.Incidence.ProjectiveGrid

namespace Targets.C06B

open Classical

def projPt100 (F : Type*) [Field F] : Specs.MainStatement.ProjPoint F :=
  Quotient.mk (Specs.MainStatement.dilationSetoid F)
    ⟨![1, 0, 0], fun h => one_ne_zero (congrFun h 0)⟩

def projPt010 (F : Type*) [Field F] : Specs.MainStatement.ProjPoint F :=
  Quotient.mk (Specs.MainStatement.dilationSetoid F)
    ⟨![0, 1, 0], fun h => one_ne_zero (congrFun h 1)⟩

def affinePt {F : Type*} [Field F] (x y : F) : Specs.MainStatement.ProjPoint F :=
  Quotient.mk (Specs.MainStatement.dilationSetoid F)
    ⟨![x, y, 1], fun h => one_ne_zero (congrFun h 2)⟩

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
            ∃ a ∈ A, ∃ b ∈ B, φ p = affinePt a b).card :=
  Impl.Incidence.ProjectiveGrid.proj_grid_from_two_bushes

theorem affinePt_injective :
    ∀ {F : Type} [Field F] {x₁ y₁ x₂ y₂ : F},
      affinePt x₁ y₁ = affinePt x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂ :=
  Impl.Incidence.ProjectiveGrid.affinePt_injective

theorem affine_vertical_rescale :
    ∀ {F : Type} [Field F] (b b' : F), b ≠ b' →
      ∃ (τ_P : Specs.MainStatement.ProjPoint F ≃ Specs.MainStatement.ProjPoint F)
        (τ_L : Specs.MainStatement.ProjLine F ≃ Specs.MainStatement.ProjLine F),
        (∀ p l, Specs.MainStatement.projIncident (τ_P p) (τ_L l) ↔
          Specs.MainStatement.projIncident p l) ∧
        τ_P (projPt100 F) = projPt100 F ∧
        τ_P (projPt010 F) = projPt010 F ∧
        (∀ x y : F, τ_P (affinePt x y) = affinePt x ((y - b) / (b' - b))) :=
  Impl.Incidence.ProjectiveGrid.affine_vertical_rescale

theorem nonhoriz_line_collinear_formula :
    ∀ {F : Type} [Field F] (l : Specs.MainStatement.ProjLine F) (x₀ x₁ x t : F),
      ¬ Specs.MainStatement.projIncident (projPt100 F) l →
      Specs.MainStatement.projIncident (affinePt x₀ 0) l →
      Specs.MainStatement.projIncident (affinePt x₁ 1) l →
      Specs.MainStatement.projIncident (affinePt x t) l →
      x = (1 - t) * x₀ + t * x₁ :=
  Impl.Incidence.ProjectiveGrid.nonhoriz_line_collinear_formula

theorem nonhoriz_line_two_points_unique :
    ∀ {F : Type} [Field F] (l₁ l₂ : Specs.MainStatement.ProjLine F) (x₀ x₁ : F),
      Specs.MainStatement.projIncident (affinePt x₀ 0) l₁ →
      Specs.MainStatement.projIncident (affinePt x₁ 1) l₁ →
      Specs.MainStatement.projIncident (affinePt x₀ 0) l₂ →
      Specs.MainStatement.projIncident (affinePt x₁ 1) l₂ →
      l₁ = l₂ :=
  Impl.Incidence.ProjectiveGrid.nonhoriz_line_two_points_unique

theorem nonhoriz_line_at_most_one_on_row :
    ∀ {F : Type} [Field F] (l : Specs.MainStatement.ProjLine F) (x₁ x₂ b : F),
      ¬ Specs.MainStatement.projIncident (projPt100 F) l →
      Specs.MainStatement.projIncident (affinePt x₁ b) l →
      Specs.MainStatement.projIncident (affinePt x₂ b) l →
      x₁ = x₂ :=
  Impl.Incidence.ProjectiveGrid.nonhoriz_line_at_most_one_on_row

theorem affinePt_at_most_one_horiz_line :
    ∀ {F : Type} [Field F] (l₁ l₂ : Specs.MainStatement.ProjLine F) (x y : F),
      Specs.MainStatement.projIncident (projPt100 F) l₁ →
      Specs.MainStatement.projIncident (projPt100 F) l₂ →
      Specs.MainStatement.projIncident (affinePt x y) l₁ →
      Specs.MainStatement.projIncident (affinePt x y) l₂ →
      l₁ = l₂ :=
  Impl.Incidence.ProjectiveGrid.affinePt_at_most_one_horiz_line

end Targets.C06B
