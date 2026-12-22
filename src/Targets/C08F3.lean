import BktEstimate.Specs.WolffGeometry
import Targets.C08A
import BktEstimate.Impl.Applications.Wolff.Hairbrush.SharedEndpointPlanes

namespace Targets.C08F3

open Specs.MainStatement Specs.WolffGeometry
open Classical

theorem bad_pairs_plane_cover :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (M T : Family F),
      Lines M → T ⊆ M →
      ∀ a ∈ M, ∀ b ∈ M, Skew a b → (∀ t ∈ T, Joins a b t) →
        ∀ s ∈ T, ∃ π₀ π₁ : Line F, IsPlane3 π₀ ∧ IsPlane3 π₁ ∧
          ∀ p ∈ badPairs M T a b s,
            (p.1 ⊆ π₀ ∧ p.2 ⊆ π₀) ∨ (p.1 ⊆ π₁ ∧ p.2 ⊆ π₁) :=
  Impl.Applications.Wolff.Hairbrush.SharedEndpointPlanes.bad_pairs_plane_cover

end Targets.C08F3
