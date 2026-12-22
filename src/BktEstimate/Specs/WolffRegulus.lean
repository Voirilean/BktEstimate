import BktEstimate.Specs.WolffGeometry

/-! Homogeneous coordinates for the regulus in the proof of BKT Lemma 8.2.

Given three pairwise skew affine lines, homogenize them in dimension four.
Each pair gives complementary two-dimensional subspaces. Identify the two
summands using the projections of the third line. The three lines then lie
in the first summand, the second summand and the diagonal respectively.
All three lie on the determinant cone, in every characteristic.

For C08C use a common plane directly if any pair is coplanar. Otherwise use
the adapted frame and its determinant section. On that section the two
rulings together contribute at most 2(q+1) lines, which is at most 4 K q.
-/

namespace Specs.WolffRegulus

open Specs.WolffGeometry

abbrev Row2 (F : Type) := F × F
abbrev Block2 (F : Type) := Row2 F × Row2 F
abbrev Hom4 (F : Type) := Point F × F
abbrev RegulusFrame (F : Type) [Field F] := Hom4 F ≃ₗ[F] Block2 F
abbrev RulingIndex (F : Type) := Bool × Option F

variable {F : Type} [Field F]

def CoversLift (a : Line F) (f : Row2 F →ₗ[F] Hom4 F) : Prop :=
  ∀ x ∈ a, ∃ u : Row2 F, f u = (x, 1)

def Adapted (E : RegulusFrame F) (a b c : Line F) : Prop :=
  (∀ x ∈ a, (E (x, 1)).2 = 0) ∧
  (∀ x ∈ b, (E (x, 1)).1 = 0) ∧
  (∀ x ∈ c, (E (x, 1)).1 = (E (x, 1)).2)

def matrixDet (m : Block2 F) : F := m.1.1 * m.2.2 - m.1.2 * m.2.1

noncomputable def regulus [Fintype F] [DecidableEq F] (E : RegulusFrame F) :
    Finset (Point F) :=
  Finset.univ.filter fun x => matrixDet (E (x, 1)) = 0

/-- A fixed projective ratio between rows, or between columns after transposition. -/
def rulingParam (i : RulingIndex F) (u : Row2 F) : Block2 F :=
  let m : Block2 F := match i.2 with
    | none => (0, u)
    | some t => (u, t • u)
  if i.1 then ((m.1.1, m.2.1), (m.1.2, m.2.2)) else m

def InRuling (E : RegulusFrame F) (l : Line F) (i : RulingIndex F) : Prop :=
  ∀ x ∈ l, ∃ u : Row2 F, E (x, 1) = rulingParam i u

end Specs.WolffRegulus
