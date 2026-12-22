import BktEstimate.Specs.MainStatement
import Mathlib.Data.Fintype.Pi

namespace Specs.CombinatoricsHelpers

/-- Iterated `n`-fold sumset `A + ... + A` (`0` gives `{0}`). -/
def iterSum {α : Type*} [Add α] [Zero α] [DecidableEq α] (A : Finset α) : ℕ → Finset α
  | 0 => {0}
  | n + 1 => Specs.MainStatement.sumset (iterSum A n) A

/-- Iterated `n`-fold product set `A * ... * A` (`0` gives `{1}`). -/
def iterProd {α : Type*} [Mul α] [One α] [DecidableEq α] (A : Finset α) : ℕ → Finset α
  | 0 => {1}
  | n + 1 => Specs.MainStatement.prodset (iterProd A n) A

/-- Multivariate integer polynomial expression tree in `n` variables. -/
inductive PolyExpr : ℕ → Type
  | var {n : ℕ} (i : Fin n) : PolyExpr n
  | zero {n : ℕ} : PolyExpr n
  | one {n : ℕ} : PolyExpr n
  | add {n : ℕ} (p q : PolyExpr n) : PolyExpr n
  | sub {n : ℕ} (p q : PolyExpr n) : PolyExpr n
  | mul {n : ℕ} (p q : PolyExpr n) : PolyExpr n

/-- Evaluate a `PolyExpr n` on a tuple `x : Fin n → F`. -/
def evalPoly {n : ℕ} {F : Type*} [Ring F] (x : Fin n → F) : PolyExpr n → F
  | .var i => x i
  | .zero => 0
  | .one => 1
  | .add p q => evalPoly x p + evalPoly x q
  | .sub p q => evalPoly x p - evalPoly x q
  | .mul p q => evalPoly x p * evalPoly x q

/-- Image of `A^n` under a `PolyExpr n`. -/
noncomputable def evalPolySet {n : ℕ} (F : Type*) [Field F] [DecidableEq F]
    (A : Finset F) (p : PolyExpr n) : Finset F := by
  classical
  exact (Fintype.piFinset (fun _ : Fin n => A)).image (fun x => evalPoly x p)

end Specs.CombinatoricsHelpers
