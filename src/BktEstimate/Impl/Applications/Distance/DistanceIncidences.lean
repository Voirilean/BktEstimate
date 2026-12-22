import BktEstimate.Specs.MainStatement
import BktEstimate.Impl.Applications.Distance.PinnedCollisions
import BktEstimate.Impl.Applications.Distance.PerpendicularBisectors

namespace Impl.Applications.Distance.DistanceIncidences

open Specs.MainStatement

/-- Transfer the off-diagonal collisions at a good pivot to distinct
point-line incidences, keeping the diagonal term separately. -/
theorem distance_set_incidence_bound :
    ∀ (p : ℕ) [Fact p.Prime], p % 4 = 3 →
      ∀ P : Finset (ZMod p × ZMod p), P.Nonempty →
        ∃ (X : Finset (ProjPoint (ZMod p))) (L : Finset (ProjLine (ZMod p))),
          X.card = P.card ∧ L.card = P.card - 1 ∧
          P.card ^ 2 ≤ (distanceSet P).card * (P.card + projIncidences X L) := by
  classical
  intro p hp hmod P hP
  obtain ⟨u, hu, hcount⟩ :=
    Impl.Applications.Distance.PinnedCollisions.exists_pivot_with_many_collisions P hP
  obtain ⟨ι, ℓ, hι, hℓ, hinc⟩ :=
    Impl.Applications.Distance.PerpendicularBisectors.bisector_incidence_embedding p hmod u
  have hinj : Set.InjOn ℓ (↑(P.erase u) : Set (ZMod p × ZMod p)) :=
    hℓ.mono (fun _ ha => (Finset.mem_erase.mp ha).1)
  refine ⟨P.image ι, (P.erase u).image ℓ, Finset.card_image_of_injective _ hι,
    (Finset.card_image_of_injOn hinj).trans (Finset.card_erase_of_mem hu), ?_⟩
  refine hcount.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left ?_ _))
  unfold projIncidences
  refine Finset.card_le_card_of_injOn (fun xa => (ι xa.1, ℓ xa.2)) ?_ ?_
  · intro xa hxa
    obtain ⟨hmem, heq⟩ := Finset.mem_filter.mp hxa
    obtain ⟨hx, ha⟩ := Finset.mem_product.mp hmem
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ ha⟩,
       (hinc _ _ (Finset.mem_erase.mp ha).1).mpr heq⟩
  · intro xa hxa yb hyb heq
    have ha := (Finset.mem_product.mp (Finset.mem_filter.mp hxa).1).2
    have hb := (Finset.mem_product.mp (Finset.mem_filter.mp hyb).1).2
    exact Prod.ext (hι (congrArg Prod.fst heq)) (hinj ha hb (congrArg Prod.snd heq))

end Impl.Applications.Distance.DistanceIncidences
