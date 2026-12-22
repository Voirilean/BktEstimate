import BktEstimate.Specs.WolffGeometry
import Mathlib.Data.Fintype.Pi

/-! Affine geometry for the point-line and hairbrush arguments in BKT §8. -/

namespace Impl.Applications.Wolff.AffineGeometry.Main

open Specs.MainStatement Specs.WolffGeometry

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem line_card (l : Line F) (hl : IsLine3 l) : l.card = Fintype.card F := by
  obtain ⟨p, v, hv, rfl⟩ := hl
  refine (Finset.card_image_of_injective _ ?_).trans (Finset.card_univ)
  intro a b hab
  exact smul_left_injective F hv (add_left_cancel hab)

/-- The affine combinations of two distinct points fill the line:
the inclusion follows by expanding the original parameter, and the
cardinalities agree since both directions are nonzero. -/
theorem line_through (l : Line F) (x y : Point F) (hl : IsLine3 l)
    (hxy : x ≠ y) (hx : x ∈ l) (hy : y ∈ l) :
    l = Finset.univ.image (fun t : F => x + t • (y - x)) := by
  have hnew : IsLine3 (Finset.univ.image (fun t : F => x + t • (y - x))) :=
    ⟨x, y - x, sub_ne_zero.mpr hxy.symm, rfl⟩
  symm
  refine Finset.eq_of_subset_of_card_le ?_ (le_of_eq ((line_card _ hl).trans (line_card _ hnew).symm))
  obtain ⟨p, v, _, rfl⟩ := hl
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
  intro z hz
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hz
  refine Finset.mem_image.mpr ⟨a + t * (b - a), Finset.mem_univ _, ?_⟩
  simp only [add_smul, mul_smul, sub_smul, add_sub_add_left_eq_sub, add_assoc]

theorem line_eq (l k : Line F) (x y : Point F) (hl : IsLine3 l) (hk : IsLine3 k)
    (hxy : x ≠ y) (hxl : x ∈ l) (hyl : y ∈ l) (hxk : x ∈ k) (hyk : y ∈ k) :
    l = k :=
  (line_through _ _ _ hl hxy hxl hyl).trans (line_through _ _ _ hk hxy hxk hyk).symm

private def pairing (n p : Point F) := ∑ i, n i * p i

omit [Fintype F] [DecidableEq F] in
private theorem pairing_shift (n p v : Point F) (t : F) :
    pairing n (p + t • v) = pairing n p + t * pairing n v := by
  simp only [pairing, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]

theorem line_in_plane (l π : Line F) (x y : Point F) (hl : IsLine3 l)
    (hπ : IsPlane3 π) (hxy : x ≠ y) (hxl : x ∈ l) (hyl : y ∈ l)
    (hxπ : x ∈ π) (hyπ : y ∈ π) : l ⊆ π := by
  obtain ⟨n, d, _, rfl⟩ := hπ
  have hx : pairing n x = d := (Finset.mem_filter.mp hxπ).2
  have hy : pairing n y = d := (Finset.mem_filter.mp hyπ).2
  have hdir : pairing n (y - x) = 0 := by
    simpa only [pairing, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib] using
      sub_eq_zero.mpr (hy.trans hx.symm)
  rw [line_through _ _ _ hl hxy hxl hyl]
  intro z hz
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hz
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  change pairing n (x + t • (y - x)) = d
  rw [pairing_shift, hx, hdir, mul_zero, add_zero]

omit [DecidableEq F] in
/-- Two linear constraints on three coordinates have a nonzero common
solution: two coefficient vectors have the same pair of evaluations. -/
theorem common_normal (v w : Point F) :
    ∃ n : Point F, n ≠ 0 ∧ (∑ i, n i * v i) = 0 ∧ (∑ i, n i * w i) = 0 := by
  have hcard : Fintype.card (F × F) < Fintype.card (Fin 3 → F) := by
    rw [Fintype.card_prod, ← pow_two, Fintype.card_fun, Fintype.card_fin]
    exact pow_lt_pow_right₀ Fintype.one_lt_card (by decide)
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun n : Point F => (pairing n v, pairing n w)) hcard
  have hv : pairing a v = pairing b v := congrArg Prod.fst he
  have hw : pairing a w = pairing b w := congrArg Prod.snd he
  refine ⟨a - b, sub_ne_zero.mpr hab, ?_, ?_⟩
  · simpa only [pairing, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib] using sub_eq_zero.mpr hv
  · simpa only [pairing, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib] using sub_eq_zero.mpr hw

private theorem level_contains_line (n p v x : Point F) (hv : pairing n v = 0)
    (hx : x ∈ Finset.univ.image (fun t : F => p + t • v)) :
    Finset.univ.image (fun t : F => p + t • v) ⊆
      Finset.univ.filter (fun z => pairing n z = pairing n x) := by
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
  intro z hz
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hz
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [pairing_shift, hv]⟩

theorem spanning_plane (l k : Line F) (hl : IsLine3 l) (hk : IsLine3 k)
    (_hne : l ≠ k) (hmeet : Meets l k) :
    ∃ π : Line F, IsPlane3 π ∧ l ⊆ π ∧ k ⊆ π := by
  obtain ⟨x, hxl, hxk⟩ := hmeet
  obtain ⟨p, v, _, rfl⟩ := hl
  obtain ⟨q, w, _, rfl⟩ := hk
  obtain ⟨n, hn, hv, hw⟩ := common_normal v w
  exact ⟨_, ⟨n, pairing n x, hn, rfl⟩, level_contains_line n p v x hv hxl,
    level_contains_line n q w x hw hxk⟩

end Impl.Applications.Wolff.AffineGeometry.Main
