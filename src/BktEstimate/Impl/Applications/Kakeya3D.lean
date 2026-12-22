import BktEstimate.Specs.MainStatement
import BktEstimate.Impl.Applications.WolffAxiom3D
import Mathlib.Data.Matrix.Notation

/-! The Besicovitch-set consequence of BKT Theorem 8.1. -/

namespace Impl.Applications.Kakeya3D

open Specs.MainStatement
open scoped BigOperators

variable {F : Type} [Field F]

/-- The affine chart of projective directions with first coordinate one. -/
private def direction (u : F × F) : Fin 3 → F := ![1, u.1, u.2]

private theorem direction_ne_zero (u : F × F) : direction u ≠ 0 := by
  intro h
  simpa [direction] using congrFun h (0 : Fin 3)

variable [Fintype F] [DecidableEq F]

private def selectedLine (p : Fin 3 → F) (u : F × F) : Finset (Fin 3 → F) :=
  Finset.univ.image (fun t : F => p + t • direction u)

private theorem selectedLine_mem (p : Fin 3 → F) (u : F × F) (t : F) :
    p + t • direction u ∈ selectedLine p u :=
  Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩

private theorem selectedLine_injective (base : F × F → Fin 3 → F) :
    Function.Injective (fun u => selectedLine (base u) u) := by
  intro u v h
  change selectedLine (base u) u = selectedLine (base v) v at h
  have hmem (t : F) : base u + t • direction u ∈ selectedLine (base v) v := by
    rw [← h]
    exact selectedLine_mem (base u) u t
  obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (hmem 0)
  obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (hmem 1)
  have hdiff : (s - r) • direction v = direction u := calc
    (s - r) • direction v =
        (base v + s • direction v) - (base v + r • direction v) := by
      rw [sub_smul, add_sub_add_left_eq_sub]
    _ = direction u := by
      rw [hs, hr]
      simp
  have hsr : s - r = 1 := by
    simpa [direction, Pi.smul_apply] using congrFun hdiff (0 : Fin 3)
  rw [hsr, one_smul] at hdiff
  apply Prod.ext
  · simpa [direction] using congrFun hdiff.symm (1 : Fin 3)
  · simpa [direction] using congrFun hdiff.symm (2 : Fin 3)

/-- If a chosen line lies in a plane, its direction is orthogonal to the normal. -/
private theorem normal_direction (p n : Fin 3 → F) (u : F × F) (b : F)
    (h : selectedLine p u ⊆
      Finset.univ.filter (fun x => (∑ i, n i * x i) = b)) :
    n 0 + n 1 * u.1 + n 2 * u.2 = 0 := by
  have h0 : (∑ i, n i * p i) = b := by
    simpa only [zero_smul, add_zero] using
      (Finset.mem_filter.mp (h (selectedLine_mem p u 0))).2
  have h1 : (∑ i, n i * (p i + direction u i)) = b := by
    simpa only [one_smul, Pi.add_apply] using
      (Finset.mem_filter.mp (h (selectedLine_mem p u 1))).2
  simp only [mul_add, Finset.sum_add_distrib, h0] at h1
  have hz : (∑ i, n i * direction u i) = 0 :=
    add_left_cancel (h1.trans (add_zero b).symm)
  simpa [Fin.sum_univ_three, direction, add_assoc] using hz

/-- In the chart, a nonzero normal permits at most one line direction per value
of a free coordinate. If only its first coordinate is nonzero, it permits none. -/
private theorem direction_count (n : Fin 3 → F) (hn : n ≠ 0) :
    (Finset.univ.filter (fun u : F × F => n 0 + n 1 * u.1 + n 2 * u.2 = 0)).card
      ≤ Fintype.card F := by
  classical
  let D := Finset.univ.filter (fun u : F × F => n 0 + n 1 * u.1 + n 2 * u.2 = 0)
  change D.card ≤ Fintype.card F
  by_cases hn2 : n 2 = 0
  · by_cases hn1 : n 1 = 0
    · have hn0 : n 0 ≠ 0 := by
        intro h0
        apply hn
        funext i
        fin_cases i
        · exact h0
        · exact hn1
        · exact hn2
      have hempty : D = ∅ := by
        ext u
        simp [D, hn0, hn1, hn2]
      simp [hempty]
    · have hf : Function.Injective (fun u : D => u.val.2) := by
        intro u v h
        have hu := (Finset.mem_filter.mp u.property).2
        have hv := (Finset.mem_filter.mp v.property).2
        simp only [hn2, zero_mul, add_zero] at hu hv
        exact Subtype.ext (Prod.ext (mul_left_cancel₀ hn1 (add_left_cancel
          (hu.trans hv.symm))) h)
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ hf
  · have hf : Function.Injective (fun u : D => u.val.1) := by
      intro u v h
      change u.val.1 = v.val.1 at h
      have hu := (Finset.mem_filter.mp u.property).2
      have hv := (Finset.mem_filter.mp v.property).2
      rw [h] at hu
      exact Subtype.ext (Prod.ext h (mul_left_cancel₀ hn2 (add_left_cancel
        (hu.trans hv.symm))))
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ hf

theorem kakeya3d : Kakeya3D_Prop := by
  classical
  obtain ⟨ε, hε, hbound⟩ := Impl.Applications.WolffAxiom3D.theorem8_1
  obtain ⟨c, hc, hestimate⟩ := hbound 1 1 1 zero_lt_one le_rfl zero_lt_one
  refine ⟨ε, c, hε, hc, ?_⟩
  intro q _ P hP
  have hchoice (u : ZMod q × ZMod q) :
      ∃ p : Fin 3 → ZMod q, ∀ t : ZMod q, p + t • direction u ∈ P :=
    hP (direction u) (direction_ne_zero u)
  choose base hbase using hchoice
  let line (u : ZMod q × ZMod q) := selectedLine (base u) u
  let L := Finset.univ.image line
  have hcard : L.card = q ^ 2 := by
    change (Finset.univ.image line).card = q ^ 2
    rw [Finset.card_image_of_injective _ (selectedLine_injective base), Finset.card_univ,
      Fintype.card_prod, ZMod.card, pow_two]
  have hcardReal : (L.card : ℝ) = (q : ℝ) ^ 2 := by exact_mod_cast hcard
  refine hestimate q L P ?_ ?_ (by rw [one_mul, hcardReal]) (by rw [one_mul, hcardReal]) ?_
  · intro l hl
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hl
    exact ⟨base u, direction u, direction_ne_zero u, rfl⟩
  · intro π hπ
    obtain ⟨n, b, hn, rfl⟩ := hπ
    let D := Finset.univ.filter (fun u : ZMod q × ZMod q =>
      n 0 + n 1 * u.1 + n 2 * u.2 = 0)
    have hs : L.filter (fun l => l ⊆
        Finset.univ.filter (fun x => (∑ i, n i * x i) = b)) ⊆ D.image line := by
      intro l hl
      obtain ⟨hl, hin⟩ := Finset.mem_filter.mp hl
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hl
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, normal_direction (base u) n u b hin⟩)
    have hd := direction_count n hn
    rw [ZMod.card] at hd
    have hle := (Finset.card_le_card hs).trans (Finset.card_image_le.trans hd)
    rw [one_mul]
    exact_mod_cast hle
  · intro l hl x hx
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
    exact hbase u t

end Impl.Applications.Kakeya3D
