import BktEstimate.Specs.MainStatement
import BktEstimate.Impl.Incidence.DenseGridPruning

namespace Targets.C06A4M4

theorem prune_dense_grid :
    ∀ {α β : Type} [DecidableEq α] [DecidableEq β]
      (U : Finset α) (V : Finset β) (G : Finset (α × β)) (K : ℝ),
      G ⊆ U ×ˢ V → U.Nonempty → V.Nonempty → 1 ≤ K →
      (U.card : ℝ) * (V.card : ℝ) ≤ (G.card : ℝ) * K →
      ∃ U₀ ⊆ U, ∃ V₀ ⊆ V, ∃ G₀ ⊆ G,
        U₀.Nonempty ∧ V₀.Nonempty ∧ G₀ ⊆ U₀ ×ˢ V₀ ∧
        (U.card : ℝ) * (V.card : ℝ) ≤ (G₀.card : ℝ) * (2 * K) ∧
        (∀ u ∈ U₀, (V₀.card : ℝ) ≤
          ((G₀.filter fun p => p.1 = u).card : ℝ) * (4 * K)) ∧
        (∀ v ∈ V₀, (U₀.card : ℝ) ≤
          ((G₀.filter fun p => p.2 = v).card : ℝ) * (4 * K)) :=
  Impl.Incidence.DenseGridPruning.prune_dense_grid

end Targets.C06A4M4
