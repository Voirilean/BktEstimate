import BktEstimate.Specs.MainStatement
import BktEstimate.Impl.Incidence.TypedGridProductPaths

namespace Impl.Incidence.ExceptionalConcentrated

open Specs.MainStatement (prodset)
open Impl.Incidence.TypedGridProductPaths (goodGridProducts)

/-- The "concentrated labels" branch of the exceptional-products dichotomy.

    The branch is vacuous: among the hypotheses fed to this case there is both
    the statement `P` (every `T ⊆ S` with `(T.card : ℝ)^6 ≤ s^3 u^2 v` satisfies
    `(2K)·|G ∩ π^{-1}(T)| < uv`) and its negation `¬ P`.  Hence the hypotheses
    are inconsistent and the existential conclusion follows by ex falso.

    Since the conclusion is empty of computational content on this branch, the
    constants may be chosen arbitrarily (we take `c = C = 1`). -/
theorem concentrated_case :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧
      ∀ {α : Type} [CommGroup α] [DecidableEq α]
        (U V : Finset α) (G : Finset (α × α)) (K : ℝ),
        let S := G.image fun p => p.1 * p.2
        let missing := (U ×ˢ V).filter fun p => p.1 * p.2 ∉ S
        G ⊆ U ×ˢ V → U.Nonempty → V.Nonempty → 1 ≤ K →
        (G.card : ℝ) * K ≥ (U.card : ℝ) * (V.card : ℝ) →
        (∀ u ∈ U, (V.card : ℝ) ≤
          ((G.filter fun p => p.1 = u).card : ℝ) * (2 * K)) →
        (∀ v ∈ V, (U.card : ℝ) ≤
          ((G.filter fun p => p.2 = v).card : ℝ) * (2 * K)) →
        K ^ 4 * ((U.card : ℝ) ^ 2 * (V.card : ℝ)) < (S.card : ℝ) ^ 3 →
        K ^ 4 * (S.card : ℝ) ^ 3 < (U.card : ℝ) * (V.card : ℝ) ^ 3 →
        (∀ T ⊆ S, (T.card : ℝ) ^ 6 ≤
          (S.card : ℝ) ^ 3 * (U.card : ℝ) ^ 2 * (V.card : ℝ) →
          (2 * K) * ((G.filter fun p => p.1 * p.2 ∈ T).card : ℝ) <
            (U.card : ℝ) * (V.card : ℝ)) →
        (∀ A ⊆ U, A.Nonempty → (S.card : ℝ) * (A.card : ℝ) ^ 2 <
          ((prodset A A).card : ℝ) * ((U.card : ℝ) * (V.card : ℝ))) →
        (S.card : ℝ) ^ 2 < (missing.card : ℝ) * (V.card : ℝ) →
        ¬ (∀ T ⊆ S, (T.card : ℝ) ^ 6 ≤
          (S.card : ℝ) ^ 3 * (U.card : ℝ) ^ 2 * (V.card : ℝ) →
          (2 * K) * ((G.filter fun p => p.1 * p.2 ∈ T).card : ℝ) <
            (U.card : ℝ) * (V.card : ℝ)) →
        ∃ W ⊆ V, W.Nonempty ∧
          (W.card : ℝ) ≥ c * K ^ (-C) * (V.card : ℝ) ∧
          (((prodset W W) \ goodGridProducts U V S V (C * K ^ C)).card : ℝ) *
            ((U.card : ℝ) * (V.card : ℝ)) ≤ C * K ^ C * (S.card : ℝ) ^ 3 := by
  refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
  intro α _ _ U V G K S missing hG hUne hVne hK hGK hrows hcols h8 h9 hP h11 h12 hnotP
  exact False.elim (hnotP hP)

end Impl.Incidence.ExceptionalConcentrated
