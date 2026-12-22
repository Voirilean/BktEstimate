import BktEstimate.Specs.WolffRegulus
import BktEstimate.Impl.Applications.Wolff.AffineGeometry.Main
import Mathlib.Data.Fintype.Option

/-! The affine trace of each member of either ruling contains at most one
affine line. We count using the homogeneous parameters directly. -/

namespace Impl.Applications.Wolff.Regulus.RulingCount.Main

open Specs.MainStatement Specs.WolffGeometry Specs.WolffRegulus
open Impl.Applications.Wolff.AffineGeometry.Main (line_card)

variable {F : Type} [Field F]

private theorem ruling_shift (i : RulingIndex F) (u v : Row2 F) (t : F) :
    rulingParam i (u + t • v) = rulingParam i u + t • rulingParam i v := by
  rcases i with ⟨b, _ | r⟩ <;> cases b <;>
    ext <;> simp [rulingParam, mul_add, mul_left_comm]

variable [Fintype F]

/-- Translating lifts along a fixed lift realizes q disjoint copies of
the affine trace inside the two-dimensional parameter space. -/
private theorem trace_card (E : RegulusFrame F) (L : Line F) (i : RulingIndex F)
    (h : InRuling E L i) : L.card ≤ Fintype.card F := by
  classical
  by_cases hL : L.Nonempty
  · obtain ⟨p, hp⟩ := hL
    let a : ↥L := ⟨p, hp⟩
    let u (x : ↥L) : Row2 F := Classical.choose (h x.val x.property)
    have hu (x : ↥L) : E (x.val, 1) = rulingParam i (u x) :=
      Classical.choose_spec (h x.val x.property)
    let f : ↥L × F → Row2 F := fun z => u z.1 + z.2 • u a
    have hf : Function.Injective f := by
      rintro ⟨x, t⟩ ⟨y, r⟩ hxy
      change u x + t • u a = u y + r • u a at hxy
      have he := congrArg (rulingParam i) hxy
      rw [ruling_shift, ruling_shift, ← hu x, ← hu y, ← hu a,
        ← map_smul, ← map_add, ← map_smul, ← map_add] at he
      have hsum := E.injective he
      have ht : t = r := by simpa using congrArg Prod.snd hsum
      subst r
      exact Prod.ext (Subtype.ext (congrArg Prod.fst (add_right_cancel hsum))) rfl
    have hc := Fintype.card_le_of_injective f hf
    simp only [Row2, Fintype.card_prod, Fintype.card_coe] at hc
    exact Nat.le_of_mul_le_mul_right hc Fintype.card_pos
  · rw [Finset.not_nonempty_iff_eq_empty.mp hL, Finset.card_empty]
    exact Nat.zero_le _

variable [DecidableEq F]

private theorem ruling_unique (E : RegulusFrame F) (l k : Line F) (i : RulingIndex F)
    (hl : IsLine3 l) (hk : IsLine3 k) (h : InRuling E l i) (h' : InRuling E k i) :
    l = k := by
  have hu : InRuling E (l ∪ k) i := by
    intro x hx
    exact (Finset.mem_union.mp hx).elim (h x) (h' x)
  have hc := trace_card E (l ∪ k) i hu
  have hl' : l = l ∪ k := Finset.eq_of_subset_of_card_le Finset.subset_union_left
    (hc.trans_eq (line_card _ hl).symm)
  have hk' : k = l ∪ k := Finset.eq_of_subset_of_card_le Finset.subset_union_right
    (hc.trans_eq (line_card _ hk).symm)
  exact hl'.trans hk'.symm

theorem ruling_count (E : RegulusFrame F) (M : Family F) (hM : Lines M)
    (h : ∀ l ∈ M, ∃ i : RulingIndex F, InRuling E l i) :
    M.card ≤ 2 * (Fintype.card F + 1) := by
  classical
  let idx (l : ↥M) : RulingIndex F := Classical.choose (h l.val l.property)
  have hidx (l : ↥M) : InRuling E l.val (idx l) :=
    Classical.choose_spec (h l.val l.property)
  have hi : Function.Injective idx := by
    intro l k heq
    apply Subtype.ext
    exact ruling_unique E l.val k.val (idx k) (hM _ l.property) (hM _ k.property)
      (heq ▸ hidx l) (hidx k)
  simpa [RulingIndex, Fintype.card_prod] using Fintype.card_le_of_injective idx hi

end Impl.Applications.Wolff.Regulus.RulingCount.Main
