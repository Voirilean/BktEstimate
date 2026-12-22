import BktEstimate.Specs.MainStatement

/-! Finite configurations for BKT §8. We write n² for the field size and D for
the loss parameter. All powers in these intermediate estimates are integral.

For the final application, take D = q^δ and n = √q. For all large q, D absorbs
64, 1/c₁, c₂ and K_W. The hypotheses of the core argument then follow from
(19). The popular chart gives at most q stems and at least n³/D⁴⁴ bristles.
After encoding, each projective line has at most n D¹³ preimages, so there are
at least n²/D⁵⁷ distinct images. Keep at most q of them. Each retained line
meets at least n/D³⁴ distinct projected points by injectivity. The incidence
lower bound n³/D⁹¹ contradicts Theorem 6.2 at α = 1 if 91δ is less than its
saving and 80δ ≤ 1/2. For bounded primes use nonemptiness of the covered set
and decrease the final positive constant. -/
namespace Specs.WolffGeometry

open Specs.MainStatement
open Classical

abbrev Point (F : Type) := Fin 3 → F
abbrev Line (F : Type) := Finset (Point F)
abbrev Family (F : Type) := Finset (Line F)

/-- Each surviving line contains many points of high degree in the same family. -/
def Rich {α : Type} [DecidableEq α] (M : Finset (Finset α)) (n D : ℝ) : Prop :=
  ∀ l ∈ M, n ^ 2 / D ^ 3 ≤
    ((l.filter fun p => n / D ^ 3 ≤ ((M.filter fun k => p ∈ k).card : ℝ)).card : ℝ)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

structure Scale (F : Type) [Fintype F] (n D : ℝ) : Prop where
  loss : 64 ≤ D
  room : D ^ 80 ≤ n
  size : (Fintype.card F : ℝ) = n ^ 2

def Lines (M : Family F) : Prop := ∀ l ∈ M, IsLine3 l

def PlaneBound (M : Family F) (B : ℝ) : Prop :=
  ∀ π : Line F, IsPlane3 π → ((M.filter fun l => l ⊆ π).card : ℝ) ≤ B

def Meets (l k : Line F) : Prop := ∃ p ∈ l, p ∈ k

def Joins (a b s : Line F) : Prop := Meets s a ∧ Meets s b

def Skew (a b : Line F) : Prop :=
  Disjoint a b ∧ ¬ ∃ π : Line F, IsPlane3 π ∧ a ⊆ π ∧ b ⊆ π

/-- Lemma 8.2 applies even when the three test lines are outside M. -/
def TripleBound (M : Family F) (B : ℝ) : Prop :=
  ∀ a b c : Line F, IsLine3 a → IsLine3 b → IsLine3 c →
    Disjoint a b → Disjoint a c → Disjoint b c →
    ∀ U ⊆ M, (∀ s ∈ U, Joins a b s ∧ Meets s c) → (U.card : ℝ) ≤ B

structure Core (M : Family F) (n D : ℝ) : Prop where
  lines : Lines M
  nonempty : M.Nonempty
  size : (M.card : ℝ) ≤ D * n ^ 4
  planes : PlaneBound M (D * n ^ 2)
  rich : Rich M n D

/-- The refined brush in (24). Since s meets both bases, s itself is excluded. -/
noncomputable def brush (M : Family F) (a b s : Line F) : Family F :=
  M.filter fun h => Meets h s ∧ Disjoint h a ∧ Disjoint h b

/-- Off-diagonal pairs with intersecting stems in the second moment on p. 25. -/
noncomputable def badPairs (M T : Family F) (a b s : Line F) :
    Finset (Line F × Line F) :=
  (T ×ˢ brush M a b s).filter fun p =>
    p.1 ≠ s ∧ ¬ Disjoint p.1 s ∧ Meets p.2 p.1

noncomputable def hits (S : Family F) (h : Line F) : Family F :=
  S.filter fun t => Meets h t

/-- The two parts of the configuration just before Lemma 8.4. -/
structure Chart (a b s : Line F) (S H : Family F) : Prop where
  left : Lines S
  right : Lines H
  stems : ∀ t ∈ S, Joins a b t ∧ Disjoint t s
  bristles : ∀ h ∈ H, Meets h s ∧ Disjoint h a ∧ Disjoint h b
  witnesses : ∀ h ∈ H, 2 ≤ (hits S h).card

/-- Projective form of Lemma 8.4, including the multiplicity of the line map. -/
def Encoded (S H : Family F) (B : ℝ) : Prop :=
  ∃ (f : Line F → ProjPoint F) (g : Line F → ProjLine F),
    Set.InjOn f (↑S : Set (Line F)) ∧
    (∀ z : ProjLine F, ((H.filter fun h => g h = z).card : ℝ) ≤ B) ∧
    ∀ t ∈ S, ∀ h ∈ H, Meets h t → projIncident (f t) (g h)

end Specs.WolffGeometry
