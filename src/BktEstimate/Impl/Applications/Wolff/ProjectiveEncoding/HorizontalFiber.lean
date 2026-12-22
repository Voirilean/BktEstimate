import BktEstimate.Specs.WolffEncoding
import BktEstimate.Impl.Applications.Wolff.ProjectiveEncoding.ProjectiveAlgebra
import Mathlib.Tactic.Ring

/-! Horizontal bristles in BKT Lemma 8.4. -/
namespace Impl.Applications.Wolff.ProjectiveEncoding.HorizontalFiber

open Specs.MainStatement Specs.WolffGeometry Specs.WolffEncoding
open Impl.Applications.Wolff.ProjectiveEncoding.ProjectiveAlgebra (proportional)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The ruling indexed by r has endpoints (A r, 0, 0) and (0, -B r, 1).
The index zero gives the pivot. -/
private def testLine (e : Frame F) (A B r : F) : Line F :=
  ray e.pt (A * r) 0 0 (-(A * r)) (-(B * r)) 1

private theorem distinct_tests (e : Frame F) {A B r s : F} (ha : A ≠ 0)
    (hb : B ≠ 0) (hrs : r ≠ s) : Disjoint (testLine e A B r) (testLine e A B s) := by
  refine Finset.disjoint_left.mpr ?_
  intro p hp hq
  obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hp
  obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hq
  obtain ⟨h₁, h₂, h₃⟩ := e.inj (ht.trans hu.symm)
  simp only [zero_add, one_mul] at h₂ h₃
  subst u
  have hx : r * (1 - t) = s * (1 - t) := by
    apply mul_left_cancel₀ ha
    calc
      _ = A * r + -(A * r) * t := by ring
      _ = A * s + -(A * s) * t := h₁
      _ = _ := by ring
  have hy : r * t = s * t := by
    apply mul_left_cancel₀ hb
    simpa only [neg_mul, neg_inj, mul_assoc] using h₂
  apply hrs
  calc
    r = r * (1 - t) + r * t := by ring
    _ = s * (1 - t) + s * t := by rw [hx, hy]
    _ = s := by ring

private theorem hits_test (e : Frame F) (d d' : Bristle F) (hw : d.w = 0)
    (heq : lineCode d' = lineCode d) (r : F) :
    Meets (bristleLine e d') (testLine e (d.u * d.z) (d.v * (d.z - 1)) r) := by
  obtain ⟨c, hc, hu, hv, hw'⟩ := proportional d' d heq
  let a := d'.z * (1 - d'.z) * r / c
  have ha : a * c = d'.z * (1 - d'.z) * r := div_mul_cancel₀ _ hc
  refine ⟨_, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩,
    Finset.mem_image.mpr ⟨d'.z, Finset.mem_univ _, ?_⟩⟩
  simp only [zero_add, one_mul, hw', hw, mul_zero, zero_mul, add_zero]
  apply congrArg₂ (fun x y => e.pt x y d'.z)
  · apply mul_right_cancel₀ hc
    calc
      _ = c * (d.u * d.z) * (1 - d'.z) * r := by ring
      _ = d'.u * (a * c) := by rw [hu.symm, ha]; ring
      _ = _ := by ring
  · apply mul_right_cancel₀ hc
    calc
      _ = -(c * (d.v * (d.z - 1))) * d'.z * r := by ring
      _ = d'.v * (a * c) := by rw [hv.symm, ha]; ring
      _ = _ := by ring

theorem horizontal_fiber :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (e : Frame F) (d : Bristle F),
      d.w = 0 → FiberPair e d := by
  intro F _ _ _ e d hw
  let A := d.u * d.z
  let B := d.v * (d.z - 1)
  have ha : A ≠ 0 := mul_ne_zero d.hu d.hz
  have hb : B ≠ 0 := mul_ne_zero d.hv (sub_ne_zero.mpr d.hz1)
  have hzero : testLine e A B 0 = pivot e := by simp [testLine, pivot]
  have hline (r : F) : IsLine3 (testLine e A B r) :=
    e.straight _ _ _ _ _ _ (Or.inr (Or.inr one_ne_zero))
  refine ⟨testLine e A B 1, testLine e A B d.z, hline _, hline _,
    distinct_tests e ha hb (Ne.symm d.hz1), ?_, ?_, ?_⟩
  · rw [← hzero]
    exact distinct_tests e ha hb one_ne_zero
  · rw [← hzero]
    exact distinct_tests e ha hb d.hz
  · intro d' heq
    exact ⟨hits_test e d d' hw heq 1, hits_test e d d' hw heq d.z⟩

end Impl.Applications.Wolff.ProjectiveEncoding.HorizontalFiber

