import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Prod

namespace Specs.MainStatement

open scoped BigOperators

/-- Sumset `A + B = {a + b | a ∈ A, b ∈ B}`. -/
def sumset {α : Type*} [Add α] [DecidableEq α] (A B : Finset α) : Finset α :=
  (A ×ˢ B).image fun p => p.1 + p.2

/-- Product set `A · B = {a * b | a ∈ A, b ∈ B}`. -/
def prodset {α : Type*} [Mul α] [DecidableEq α] (A B : Finset α) : Finset α :=
  (A ×ˢ B).image fun p => p.1 * p.2

/-- Non-zero vectors in `F³`. -/
abbrev NonzeroVec3 (F : Type*) [Zero F] := {v : Fin 3 → F // v ≠ 0}

/-- Dilation equivalence on `F³ \ {0}`: `u ~ v` iff `∃ c : Fˣ, u = (c : F) • v`. -/
def dilationSetoid (F : Type*) [Field F] : Setoid (NonzeroVec3 F) where
  r u v := ∃ c : Fˣ, u.1 = (c : F) • v.1
  iseqv :=
    ⟨fun _ => ⟨1, by simp⟩,
     fun ⟨c, h⟩ => ⟨c⁻¹, by simp [h, smul_smul]⟩,
     fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => ⟨c₁ * c₂, by simp [h₁, h₂, smul_smul, Units.val_mul]⟩⟩

/-- Projective points in `PF³ = (F³ \ {0}) / Fˣ`. -/
def ProjPoint (F : Type*) [Field F] := Quotient (dilationSetoid F)

/-- Projective lines in `PF³`, represented dually by non-zero linear forms up to scaling. -/
def ProjLine (F : Type*) [Field F] := Quotient (dilationSetoid F)

noncomputable instance instFiniteProjPoint (F : Type*) [Field F] [Fintype F] :
    Finite (ProjPoint F) :=
  Quotient.finite (dilationSetoid F)

noncomputable instance instFiniteProjLine (F : Type*) [Field F] [Fintype F] :
    Finite (ProjLine F) :=
  Quotient.finite (dilationSetoid F)

/-- Incidence between a projective point `[(x,y,z)]` and a projective line `[(a,b,c)]`:
`a*x + b*y + c*z = 0`. -/
def projIncident {F : Type*} [Field F] : ProjPoint F → ProjLine F → Prop :=
  Quotient.lift₂
    (fun p l => (∑ i : Fin 3, p.1 i * l.1 i) = 0)
    (by
      intro p₁ l₁ p₂ l₂ ⟨c₁, hp⟩ ⟨c₂, hl⟩
      have hdot : (∑ i : Fin 3, p₁.1 i * l₁.1 i) =
          (c₁ : F) * (c₂ : F) * (∑ i : Fin 3, p₂.1 i * l₂.1 i) := by
        simp [hp, hl, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
      dsimp only
      rw [hdot, mul_eq_zero, mul_eq_zero]
      simp [Units.ne_zero])

/-- Number of point-line incidences in `P × L`. -/
noncomputable def projIncidences {F : Type*} [Field F]
    (P : Finset (ProjPoint F)) (L : Finset (ProjLine F)) : ℕ := by
  classical
  exact ((P ×ˢ L).filter fun pl => projIncident pl.1 pl.2).card

/-- Squared Euclidean-type distance in `F²`: `d((x₁, y₁), (x₂, y₂)) = (x₁ - x₂)² + (y₁ - y₂)²`. -/
def sqDist {F : Type*} [Ring F] (p₁ p₂ : F × F) : F :=
  (p₁.1 - p₂.1) ^ 2 + (p₁.2 - p₂.2) ^ 2

/-- Distance set `Δ(P) = {d(p, p') | p, p' ∈ P}` in `F`. -/
def distanceSet {F : Type*} [Ring F] [DecidableEq F] (P : Finset (F × F)) : Finset F :=
  (P ×ˢ P).image fun pq => sqDist pq.1 pq.2

/-- An affine line in `F³` as its `Finset` of points `{p₀ + t • v | t ∈ F}` with `v ≠ 0`. -/
def IsLine3 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (l : Finset (Fin 3 → F)) : Prop :=
  ∃ (p₀ v : Fin 3 → F), v ≠ 0 ∧ l = Finset.univ.image (fun t : F => p₀ + t • v)

/-- An affine 2-plane in `F³` as its `Finset` of points `{x | ∑ i, n i * x i = d}` with `n ≠ 0`. -/
def IsPlane3 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (π : Finset (Fin 3 → F)) : Prop :=
  ∃ (n : Fin 3 → F) (d : F), n ≠ 0 ∧
    π = Finset.univ.filter (fun x : Fin 3 → F => (∑ i : Fin 3, n i * x i) = d)

/-- A Besicovitch set `P ⊆ F³` contains a line in every non-zero direction. -/
def IsBesicovitchSet {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : Finset (Fin 3 → F)) : Prop :=
  ∀ v : Fin 3 → F, v ≠ 0 → ∃ p₀ : Fin 3 → F, ∀ t : F, p₀ + t • v ∈ P

/-- Theorem 1.1 (Bourgain-Katz-Tao sum-product estimate in `Z/qZ`). -/
def Theorem1_1_Prop : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ (ε c : ℝ), 0 < ε ∧ 0 < c ∧
      ∀ (q : ℕ) [Fact q.Prime] (A : Finset (ZMod q)),
        (q : ℝ) ^ δ < (A.card : ℝ) →
        (A.card : ℝ) < (q : ℝ) ^ (1 - δ) →
        c * (A.card : ℝ) ^ (1 + ε) ≤ (max (sumset A A).card (prodset A A).card : ℝ)

/-- Theorem 4.3 (Sum-product structure theorem in general finite fields). -/
def Theorem4_3_Prop : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : ℝ), 2 ≤ K →
        ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (A : Finset F),
          (Fintype.card F : ℝ) ^ δ < (A.card : ℝ) →
          ((sumset A A).card : ℝ) ≤ K * (A.card : ℝ) →
          ((prodset A A).card : ℝ) ≤ K * (A.card : ℝ) →
          ∃ (G : Subfield F) (ξ : F) (X : Finset F),
            ξ ≠ 0 ∧
            (Nat.card G : ℝ) ≤ K ^ C * (A.card : ℝ) ∧
            (X.card : ℝ) ≤ K ^ C ∧
            ∀ a ∈ A, (∃ g ∈ G, a = ξ * g) ∨ a ∈ X

/-- Theorem 6.2 (Szemerédi-Trotter type incidence bound in `PF³` for `F = Z/qZ`). -/
def Theorem6_2_Prop : Prop :=
  ∀ α : ℝ, 0 < α → α < 2 →
    ∃ (ε C : ℝ), 0 < ε ∧ 0 < C ∧
      ∀ (q : ℕ) [Fact q.Prime]
        (P : Finset (ProjPoint (ZMod q))) (L : Finset (ProjLine (ZMod q))),
        (P.card : ℝ) ≤ (q : ℝ) ^ α →
        (L.card : ℝ) ≤ (q : ℝ) ^ α →
        (projIncidences P L : ℝ) ≤ C * ((q : ℝ) ^ α) ^ ((3 : ℝ) / 2 - ε)

/-- Theorem 7.1 (Erdős distance problem in `F²` for `F = Z/pZ` with `p ≡ 3 mod 4`). -/
def Theorem7_1_Prop : Prop :=
  ∀ α₁ α₂ : ℝ, 0 < α₁ → α₁ ≤ α₂ → α₂ < 2 →
    ∃ (ε c : ℝ), 0 < ε ∧ 0 < c ∧
      ∀ (p : ℕ) [Fact p.Prime], p % 4 = 3 →
        ∀ (P : Finset (ZMod p × ZMod p)),
          (p : ℝ) ^ α₁ ≤ (P.card : ℝ) →
          (P.card : ℝ) ≤ (p : ℝ) ^ α₂ →
          c * (P.card : ℝ) ^ ((1 : ℝ) / 2 + ε) ≤ ((distanceSet P).card : ℝ)

/-- Theorem 8.1 (Wolff-axiom line collections in `(Z/qZ)³`). -/
def Theorem8_1_Prop : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    ∀ (c₁ c₂ K_W : ℝ), 0 < c₁ → c₁ ≤ c₂ → 0 < K_W →
      ∃ c : ℝ, 0 < c ∧
        ∀ (q : ℕ) [Fact q.Prime]
          (L : Finset (Finset (Fin 3 → ZMod q)))
          (P : Finset (Fin 3 → ZMod q)),
          (∀ l ∈ L, IsLine3 l) →
          (∀ π : Finset (Fin 3 → ZMod q), IsPlane3 π →
            ((L.filter fun l => l ⊆ π).card : ℝ) ≤ K_W * (q : ℝ)) →
          c₁ * (q : ℝ) ^ 2 ≤ (L.card : ℝ) →
          (L.card : ℝ) ≤ c₂ * (q : ℝ) ^ 2 →
          (∀ l ∈ L, l ⊆ P) →
          c * (q : ℝ) ^ ((5 : ℝ) / 2 + ε) ≤ (P.card : ℝ)

/-- Kakeya / Besicovitch set lower bound in `(Z/qZ)³` (Section 8). -/
def Kakeya3D_Prop : Prop :=
  ∃ (ε c : ℝ), 0 < ε ∧ 0 < c ∧
    ∀ (q : ℕ) [Fact q.Prime] (P : Finset (Fin 3 → ZMod q)),
      IsBesicovitchSet P →
      c * (q : ℝ) ^ ((5 : ℝ) / 2 + ε) ≤ (P.card : ℝ)

/-- Combined main results of Bourgain-Katz-Tao (GAFA 2004). -/
def MainPaperProp : Prop :=
  Theorem1_1_Prop ∧ Theorem4_3_Prop ∧ Theorem6_2_Prop ∧
  Theorem7_1_Prop ∧ Theorem8_1_Prop ∧ Kakeya3D_Prop

end Specs.MainStatement
