import BktEstimate.Specs.WolffEncoding
import BktEstimate.Impl.Applications.Wolff.ProjectiveEncoding.ProjectiveAlgebra

/-! The two fixed transversals for a nonhorizontal fiber in BKT, Lemma 8.4. -/

namespace Impl.Applications.Wolff.ProjectiveEncoding.SlopedFiber

open Specs.MainStatement Specs.WolffGeometry Specs.WolffEncoding
open Impl.Applications.Wolff.ProjectiveEncoding.ProjectiveAlgebra (proportional)

theorem sloped_fiber :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (e : Frame F) (d : Bristle F),
      d.w ≠ 0 → FiberPair e d := by
  intro F _ _ _ e d hw
  let α := d.u * d.z / d.w
  let β := d.v * (d.z - 1) / d.w
  have hα : -α ≠ 0 := neg_ne_zero.mpr (div_ne_zero (mul_ne_zero d.hu d.hz) hw)
  have hβ : -β ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (mul_ne_zero d.hv (sub_ne_zero.mpr d.hz1)) hw)
  refine ⟨ray e.pt (-α) 0 0 0 1 0, ray e.pt 0 (-β) 1 1 0 0,
    e.straight _ _ _ _ _ _ (.inr (.inl one_ne_zero)),
    e.straight _ _ _ _ _ _ (.inl one_ne_zero), ?_, ?_, ?_, ?_⟩
  · refine Finset.disjoint_left.mpr ?_
    intro a ha hb
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp ha
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hb
    exact (zero_ne_one : (0 : F) ≠ 1) (by simpa using (e.inj (hr.trans ht.symm)).2.2)
  · refine Finset.disjoint_left.mpr ?_
    intro a ha hb
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp ha
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hb
    exact hα (by simpa using (e.inj (hr.trans ht.symm)).1)
  · refine Finset.disjoint_left.mpr ?_
    intro a ha hb
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp ha
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hb
    exact hβ (by simpa using (e.inj (hr.trans ht.symm)).2.1)
  · intro d' h
    obtain ⟨c, hc, hu, hv, hw'⟩ := proportional d' d h
    have hn : d'.w ≠ 0 := hw'.symm ▸ mul_ne_zero hc hw
    -- At height zero the x-coordinate is fixed; at height one the y-coordinate is fixed.
    let r := -(d'.z / d'.w)
    let t := -((d'.z - 1) / d'.w)
    have hx : d'.u * r = -α := by
      dsimp only [r, α]
      rw [mul_neg, ← mul_div_assoc, hu, hw', mul_div_mul_left _ _ hc]
    have hy : d'.v * t = -β := by
      dsimp only [t, β]
      rw [mul_neg, ← mul_div_assoc, hv, hw', mul_div_mul_left _ _ hc]
    have hz : d'.z + d'.w * r = 0 := by
      dsimp only [r]
      rw [mul_neg, ← mul_div_assoc, mul_div_cancel_left₀ _ hn, add_neg_cancel]
    have hz' : d'.z + d'.w * t = 1 := by
      dsimp only [t]
      rw [mul_neg, ← mul_div_assoc, mul_div_cancel_left₀ _ hn]
      ring
    constructor
    · refine ⟨e.pt (-α) (d'.v * r) 0, Finset.mem_image.mpr ⟨r, Finset.mem_univ _, ?_⟩,
        Finset.mem_image.mpr ⟨d'.v * r, Finset.mem_univ _, ?_⟩⟩
      · simp [hx, hz]
      · simp
    · refine ⟨e.pt (d'.u * t) (-β) 1, Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ?_⟩,
        Finset.mem_image.mpr ⟨d'.u * t, Finset.mem_univ _, ?_⟩⟩
      · simp [hy, hz']
      · simp

end Impl.Applications.Wolff.ProjectiveEncoding.SlopedFiber
