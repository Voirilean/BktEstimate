import BktEstimate.Specs.MainStatement
import BktEstimate.Specs.CombinatoricsHelpers
import BktEstimate.Impl.Combinatorics.SumsetFoundations

namespace Targets.C01

/-- Lemma 2.1 (Dilation sumset lower bound in finite fields). -/
theorem dilation_sumset_lower_bound :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (A B : Finset F),
      A.Nonempty → B.Nonempty →
      ∃ ξ : F, ξ ≠ 0 ∧
        min ((A.card : ℝ) * (B.card : ℝ) / 2) ((Fintype.card F : ℝ) / 10) ≤
          ((Specs.MainStatement.sumset A (B.image (ξ * ·))).card : ℝ) :=
  Impl.Combinatorics.SumsetFoundations.dilation_sumset_lower_bound

/-- Cauchy-Schwarz `L^2` dilation sumset lower bound (for general finite fields). -/
theorem l2_dilation_sumset_lower_bound :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (A B : Finset F),
      A.Nonempty → B.Nonempty →
      ∃ ξ : F, ξ ≠ 0 ∧
        ((A.card : ℝ) * (B.card : ℝ)) ^ 2 /
          (((A.card : ℝ) * (B.card : ℝ)) ^ 2 / ((Fintype.card F : ℝ) - 1) +
            (A.card : ℝ) * (B.card : ℝ)) ≤
          ((Specs.MainStatement.sumset A (B.image (ξ * ·))).card : ℝ) :=
  Impl.Combinatorics.SumsetFoundations.l2_dilation_sumset_lower_bound

/-- Ruzsa triangle inequality in finite abelian groups. -/
theorem ruzsa_triangle_ineq :
    ∀ {α : Type} [AddCommGroup α] [DecidableEq α] (A B C : Finset α),
      B.Nonempty →
      (B.card : ℝ) * ((Specs.MainStatement.sumset A (C.image (-·))).card : ℝ) ≤
        ((Specs.MainStatement.sumset A (B.image (-·))).card : ℝ) *
          ((Specs.MainStatement.sumset B (C.image (-·))).card : ℝ) :=
  Impl.Combinatorics.SumsetFoundations.ruzsa_triangle_ineq

/-- Ruzsa covering lemma (Lemma 3.2). -/
theorem ruzsa_covering :
    ∀ {α : Type} [AddCommGroup α] [DecidableEq α] (A B : Finset α) (K : ℝ),
      A.Nonempty →
      ((Specs.MainStatement.sumset A B).card : ℝ) ≤ K * (A.card : ℝ) →
      ∃ X ⊆ B, (X.card : ℝ) ≤ K ∧
        ∀ b ∈ B, ∃ x ∈ X, ∃ a₁ ∈ A, ∃ a₂ ∈ A, b + a₁ = x + a₂ :=
  Impl.Combinatorics.SumsetFoundations.ruzsa_covering

/-- Additive Plünnecke-Ruzsa inequality (Lemma 2.2). -/
theorem plunnecke_ruzsa_add :
    ∀ {α : Type} [AddCommGroup α] [DecidableEq α] (A B : Finset α) (K : ℝ),
      A.Nonempty → B.Nonempty →
      ((Specs.MainStatement.sumset A B).card : ℝ) ≤ K * (A.card : ℝ) →
      ∀ m n : ℕ,
        ((Specs.MainStatement.sumset
          (Specs.CombinatoricsHelpers.iterSum B m)
          ((Specs.CombinatoricsHelpers.iterSum B n).image (-·))).card : ℝ) ≤
          K ^ (m + n) * (A.card : ℝ) :=
  Impl.Combinatorics.SumsetFoundations.plunnecke_ruzsa_add

/-- Multiplicative Plünnecke-Ruzsa inequality (Lemma 2.2). -/
theorem plunnecke_ruzsa_mul :
    ∀ {α : Type} [CommGroup α] [DecidableEq α] (A B : Finset α) (K : ℝ),
      A.Nonempty → B.Nonempty →
      ((Specs.MainStatement.prodset A B).card : ℝ) ≤ K * (A.card : ℝ) →
      ∀ m n : ℕ,
        ((Specs.MainStatement.prodset
          (Specs.CombinatoricsHelpers.iterProd B m)
          ((Specs.CombinatoricsHelpers.iterProd B n).image (·⁻¹))).card : ℝ) ≤
          K ^ (m + n) * (A.card : ℝ) :=
  Impl.Combinatorics.SumsetFoundations.plunnecke_ruzsa_mul

/-- Projective point-line incidence Cauchy-Schwarz bound (left form, Corollary 5.2). -/
theorem projIncidences_cauchy_schwarz_left :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F]
      (P : Finset (Specs.MainStatement.ProjPoint F))
      (L : Finset (Specs.MainStatement.ProjLine F)),
      (Specs.MainStatement.projIncidences P L : ℝ) ≤
        (P.card : ℝ) ^ ((1 : ℝ) / 2) * (L.card : ℝ) + (P.card : ℝ) :=
  Impl.Combinatorics.SumsetFoundations.projIncidences_cauchy_schwarz_left

/-- Projective point-line incidence Cauchy-Schwarz bound (right form, Corollary 5.2). -/
theorem projIncidences_cauchy_schwarz_right :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F]
      (P : Finset (Specs.MainStatement.ProjPoint F))
      (L : Finset (Specs.MainStatement.ProjLine F)),
      (Specs.MainStatement.projIncidences P L : ℝ) ≤
        (L.card : ℝ) ^ ((1 : ℝ) / 2) * (P.card : ℝ) + (L.card : ℝ) :=
  Impl.Combinatorics.SumsetFoundations.projIncidences_cauchy_schwarz_right

end Targets.C01
