import BktEstimate.Specs.WolffEncoding
import BktEstimate.Impl.Applications.Wolff.ProjectiveEncoding.Normalization
import BktEstimate.Impl.Applications.Wolff.ProjectiveEncoding.Parameters
import BktEstimate.Impl.Applications.Wolff.ProjectiveEncoding.ProjectiveAlgebra
import BktEstimate.Impl.Applications.Wolff.ProjectiveEncoding.SlopedFiber
import BktEstimate.Impl.Applications.Wolff.ProjectiveEncoding.HorizontalFiber

namespace Impl.Applications.Wolff.ProjectiveEncoding.Main

open Specs.MainStatement Specs.WolffGeometry Specs.WolffEncoding
open Impl.Applications.Wolff.ProjectiveEncoding.Normalization (normalize_frame)
open Impl.Applications.Wolff.ProjectiveEncoding.Parameters (chart_parameters)
open Impl.Applications.Wolff.ProjectiveEncoding.ProjectiveAlgebra (hit_incident pointCode_injective)
open Impl.Applications.Wolff.ProjectiveEncoding.SlopedFiber (sloped_fiber)
open Impl.Applications.Wolff.ProjectiveEncoding.HorizontalFiber (horizontal_fiber)
open Classical

variable {F : Type} [DecidableEq F]

/-- Choose a code on a finite family, extending it arbitrarily outside
the family. No nonemptiness of the parameter type is required. -/
private theorem choose_codes {α β : Type} (L : Family F) (realize : α → Line F)
    (code : α → β) (defaultCode : β) (hex : ∀ l ∈ L, ∃ d, l = realize d) :
    ∃ f : Line F → β, ∀ l ∈ L, ∃ d, l = realize d ∧ f l = code d := by
  refine ⟨fun l => if hl : l ∈ L then code (hex l hl).choose else defaultCode, ?_⟩
  intro l hl
  exact ⟨(hex l hl).choose, (hex l hl).choose_spec, dif_pos hl⟩

theorem projective_encoding :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (a b s : Line F) (S H : Family F) (B : ℝ),
      IsLine3 a → IsLine3 b → IsLine3 s → Skew a b → Joins a b s →
      Chart a b s S H → 0 ≤ B → TripleBound H B → Encoded S H B := by
  intro F _ _ _ a b s S H B ha hb hs hsk hjoin chart hB cap
  obtain ⟨e, rfl, rfl, rfl⟩ := normalize_frame a b s ha hb hs hsk hjoin
  obtain ⟨hS, hH⟩ := chart_parameters e S H chart
  let v : NonzeroVec3 F := ⟨coords 0 0 1, by
    intro h
    have he := congrFun h 2
    simp [coords] at he⟩
  obtain ⟨f, hf⟩ := choose_codes S (stemLine e) pointCode
    (Quotient.mk (dilationSetoid F) v) hS
  obtain ⟨g, hg⟩ := choose_codes H (bristleLine e) lineCode
    (Quotient.mk (dilationSetoid F) v) hH
  refine ⟨f, g, ?_, ?_, ?_⟩
  · intro t ht t' ht' he
    obtain ⟨p, hp, hfp⟩ := hf t ht
    obtain ⟨q, hq, hfq⟩ := hf t' ht'
    have hpq := pointCode_injective p q (hfp.symm.trans (he.trans hfq))
    rw [hp, hq, hpq]
  · intro z
    by_cases hu : (H.filter fun h => g h = z).Nonempty
    · obtain ⟨l, hl⟩ := hu
      obtain ⟨hlH, hlz⟩ := Finset.mem_filter.mp hl
      obtain ⟨d, _, hd⟩ := hg l hlH
      have pair : FiberPair e d := by
        by_cases hw : d.w = 0
        · exact horizontal_fiber e d hw
        · exact sloped_fiber e d hw
      obtain ⟨b, c, hb', hc, hbc, hbs, hcs, hpair⟩ := pair
      apply cap b c (pivot e) hb' hc hs hbc hbs hcs _ (Finset.filter_subset _ _)
      intro k hk
      obtain ⟨hkH, hkz⟩ := Finset.mem_filter.mp hk
      refine ⟨?_, (chart.bristles k hkH).1⟩
      obtain ⟨d', hkd, hgd⟩ := hg k hkH
      rw [hkd]
      exact hpair d' (hgd.symm.trans (hkz.trans (hlz.symm.trans hd)))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hu, Finset.card_empty, Nat.cast_zero]
      exact hB
  · intro t ht h hh hhit
    obtain ⟨p, hp, hfp⟩ := hf t ht
    obtain ⟨d, hd, hgd⟩ := hg h hh
    rw [hfp, hgd]
    rw [hd, hp] at hhit
    exact hit_incident e p d hhit

end Impl.Applications.Wolff.ProjectiveEncoding.Main
