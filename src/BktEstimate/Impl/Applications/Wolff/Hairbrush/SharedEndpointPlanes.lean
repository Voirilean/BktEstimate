import BktEstimate.Specs.WolffGeometry
import BktEstimate.Impl.Applications.Wolff.AffineGeometry.Main

namespace Impl.Applications.Wolff.Hairbrush.SharedEndpointPlanes

open Specs.MainStatement Specs.WolffGeometry
open Impl.Applications.Wolff.AffineGeometry.Main (line_eq line_in_plane spanning_plane)
open Classical

/-- When the stems share a point on one base, use the fixed plane of
the pivot and the opposite base. The bristle avoids the shared point. -/
private theorem in_opposite_plane
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {a b s t h π : Line F} {x : Point F}
    (hs : IsLine3 s) (ht : IsLine3 t) (hh : IsLine3 h)
    (hts : t ≠ s) (hab : Disjoint a b)
    (hπ : IsPlane3 π) (hsπ : s ⊆ π) (hbπ : b ⊆ π)
    (hxs : x ∈ s) (hxt : x ∈ t) (hxa : x ∈ a) (htb : Meets t b)
    (hha : Disjoint h a) (hhs : Meets h s) (hht : Meets h t) :
    t ⊆ π ∧ h ⊆ π := by
  obtain ⟨y, hyt, hyb⟩ := htb
  have hxy : x ≠ y := fun e => Finset.disjoint_left.mp hab (e ▸ hxa) hyb
  have htπ := line_in_plane t π x y ht hπ hxy hxt hyt (hsπ hxs) (hbπ hyb)
  obtain ⟨z, hzh, hzs⟩ := hhs
  obtain ⟨w, hwh, hwt⟩ := hht
  have hxz : x ≠ z := fun e => Finset.disjoint_left.mp hha hzh (e ▸ hxa)
  have hzw : z ≠ w := by
    intro e
    exact hts (line_eq t s x z ht hs hxz hxt (e.symm ▸ hwt) hxs hzs)
  exact ⟨htπ, line_in_plane h π z w hh hπ hzw hzh hwh (hsπ hzs) (htπ hwt)⟩

/-- BKT §8, p. 25. Two planes chosen before the pair cover all
off-diagonal intersecting stems and their common bristles. -/
theorem bad_pairs_plane_cover :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (M T : Family F),
      Lines M → T ⊆ M →
      ∀ a ∈ M, ∀ b ∈ M, Skew a b → (∀ t ∈ T, Joins a b t) →
        ∀ s ∈ T, ∃ π₀ π₁ : Line F, IsPlane3 π₀ ∧ IsPlane3 π₁ ∧
          ∀ p ∈ badPairs M T a b s,
            (p.1 ⊆ π₀ ∧ p.2 ⊆ π₀) ∨ (p.1 ⊆ π₁ ∧ p.2 ⊆ π₁) := by
  intro F _ _ _ M T hM hTM a ha b hb hab hjoin s hs
  have hsl := hM s (hTM hs)
  obtain ⟨⟨x, hxs, hxa⟩, ⟨y, hys, hyb⟩⟩ := hjoin s hs
  have hsa : s ≠ a := fun e => Finset.disjoint_left.mp hab.1 (e ▸ hys) hyb
  have hsb : s ≠ b := fun e => Finset.disjoint_left.mp hab.1 hxa (e ▸ hxs)
  obtain ⟨π₀, hp₀, hs₀, ha₀⟩ :=
    spanning_plane s a hsl (hM a ha) hsa (hjoin s hs).1
  obtain ⟨π₁, hp₁, hs₁, hb₁⟩ :=
    spanning_plane s b hsl (hM b hb) hsb (hjoin s hs).2
  refine ⟨π₀, π₁, hp₀, hp₁, ?_⟩
  rintro ⟨t, h⟩ hp
  obtain ⟨hprod, hts, hmeet, hht⟩ := Finset.mem_filter.mp hp
  obtain ⟨ht, hbrush⟩ := Finset.mem_product.mp hprod
  obtain ⟨hh, hhs, hha, hhb⟩ := Finset.mem_filter.mp hbrush
  have htl := hM t (hTM ht)
  have hhl := hM h hh
  by_cases hxt : x ∈ t
  · exact Or.inr (in_opposite_plane hsl htl hhl hts hab.1 hp₁ hs₁ hb₁
      hxs hxt hxa (hjoin t ht).2 hha hhs hht)
  have hyt : y ∈ t := by
    by_contra hyt
    -- Different endpoints on both bases would make the bases coplanar.
    obtain ⟨π, hπ, htπ, hsπ⟩ :=
      spanning_plane t s htl hsl hts (Finset.not_disjoint_iff.mp hmeet)
    obtain ⟨⟨u, hut, hua⟩, ⟨v, hvt, hvb⟩⟩ := hjoin t ht
    exact hab.2 ⟨π, hπ,
      line_in_plane a π x u (hM a ha) hπ (fun e => hxt (e.symm ▸ hut))
        hxa hua (hsπ hxs) (htπ hut),
      line_in_plane b π y v (hM b hb) hπ (fun e => hyt (e.symm ▸ hvt))
        hyb hvb (hsπ hys) (htπ hvt)⟩
  exact Or.inl (in_opposite_plane hsl htl hhl hts hab.1.symm hp₀ hs₀ ha₀
    hys hyt hyb (hjoin t ht).1 hhb hhs hht)

end Impl.Applications.Wolff.Hairbrush.SharedEndpointPlanes
