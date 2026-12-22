import BktEstimate.Specs.WolffEncoding
import BktEstimate.Impl.Applications.Wolff.AffineGeometry.Main
import Mathlib.Tactic.Ring

/-! The affine normalization at the start of the proof of BKT Lemma 8.4. -/
namespace Impl.Applications.Wolff.ProjectiveEncoding.Normalization

open Specs.MainStatement Specs.WolffGeometry Specs.WolffEncoding
open Impl.Applications.Wolff.AffineGeometry.Main

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- A point on the line may be taken as its parameter origin. -/
private theorem rebase (l : Line F) (o : Point F) (hl : IsLine3 l) (ho : o ∈ l) :
    ∃ v : Point F, l = Finset.univ.image (fun t : F => o + t • v) := by
  obtain ⟨p, v, _, rfl⟩ := hl
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ho
  refine ⟨v, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_image.mpr ⟨t - r, Finset.mem_univ _, ?_⟩
    rw [add_assoc, ← add_smul, add_sub_cancel]
  · intro hx
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨r + t, Finset.mem_univ _, by rw [add_smul, add_assoc]⟩

private def pair (n v : Point F) : F := ∑ i, n i * v i

omit [Fintype F] [DecidableEq F] in
private theorem pair_step (n p v : Point F) (r : F) :
    pair n (p + r • v) = pair n p + r * pair n v := by
  simp only [pair, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum, mul_left_comm]

private def chart (o A B C : Point F) (x y z : F) : Point F :=
  o + x • A + y • B + z • C

omit [DecidableEq F] in
/-- Separate each coordinate by a functional vanishing on the other two
directions. Skewness excludes a nonzero common normal to all three. -/
private theorem chart_inj (o A B C : Point F)
    (h : ∀ n : Point F, n ≠ 0 → pair n A = 0 → pair n B = 0 → pair n C = 0 → False)
    {x y z x' y' z' : F}
    (he : chart o A B C x y z = chart o A B C x' y' z') :
    x = x' ∧ y = y' ∧ z = z' := by
  have eval (n : Point F) := congrArg (pair n) he
  simp only [chart, pair_step] at eval
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨n, hn, hB, hC⟩ := common_normal B C
    have hA : pair n A ≠ 0 := fun ha => h n hn ha hB hC
    change pair n B = 0 at hB
    change pair n C = 0 at hC
    apply mul_right_cancel₀ hA
    simpa [hB, hC] using eval n
  · obtain ⟨n, hn, hA, hC⟩ := common_normal A C
    have hB : pair n B ≠ 0 := fun hb => h n hn hA hb hC
    change pair n A = 0 at hA
    change pair n C = 0 at hC
    apply mul_right_cancel₀ hB
    simpa [hA, hC] using eval n
  · obtain ⟨n, hn, hA, hB⟩ := common_normal A B
    have hC : pair n C ≠ 0 := fun hc => h n hn hA hB hc
    change pair n A = 0 at hA
    change pair n B = 0 at hB
    apply mul_right_cancel₀ hC
    simpa [hA, hB] using eval n

private theorem chart_straight (o A B C : Point F)
    (h : ∀ n : Point F, n ≠ 0 → pair n A = 0 → pair n B = 0 → pair n C = 0 → False)
    (x y z u v w : F) (hn : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) :
    IsLine3 (ray (chart o A B C) x y z u v w) := by
  refine ⟨chart o A B C x y z, u • A + v • B + w • C, ?_, ?_⟩
  · intro hz
    have he : chart o A B C u v w = chart o A B C 0 0 0 := by
      simp only [chart, zero_smul, add_zero, add_assoc]
      rw [add_assoc] at hz
      rw [hz, add_zero]
    obtain ⟨rfl, rfl, rfl⟩ := chart_inj o A B C h he
    simp at hn
  · unfold ray
    apply congrArg (fun f : F → Point F => Finset.univ.image f)
    funext r i
    simp only [chart, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem normalize_frame (a b s : Line F)
    (ha : IsLine3 a) (hb : IsLine3 b) (hs : IsLine3 s)
    (hab : Skew a b) (hj : Joins a b s) :
    ∃ e : Frame F, a = baseA e ∧ b = baseB e ∧ s = pivot e := by
  obtain ⟨⟨o, hos, hoa⟩, ⟨p, hps, hpb⟩⟩ := hj
  have hop : o ≠ p := fun e => Finset.disjoint_left.mp hab.1 hoa (e.symm ▸ hpb)
  obtain ⟨A, ha'⟩ := rebase a o ha hoa
  obtain ⟨B, hb'⟩ := rebase b p hb hpb
  have h : ∀ n : Point F, n ≠ 0 → pair n A = 0 → pair n B = 0 →
      pair n (p - o) = 0 → False := by
    intro n hn hA hB hC
    have hp : pair n p = pair n o := by
      apply sub_eq_zero.mp
      simpa only [pair, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib] using hC
    apply hab.2
    refine ⟨_, ⟨n, pair n o, hn, rfl⟩, ?_, ?_⟩
    · rw [ha']
      intro t ht
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change pair n (o + r • A) = pair n o
      simp [pair_step, hA]
    · rw [hb']
      intro t ht
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change pair n (p + r • B) = pair n o
      simp [pair_step, hB, hp]
  let e : Frame F :=
    ⟨chart o A B (p - o), chart_inj o A B (p - o) h, chart_straight o A B (p - o) h⟩
  refine ⟨e, ?_, ?_, ?_⟩
  · simpa [baseA, ray, e, chart] using ha'
  · rw [hb']
    unfold baseB ray
    apply congrArg (fun f : F → Point F => Finset.univ.image f)
    funext r
    simp [e, chart, add_right_comm o (r • B) (p - o)]
  · simpa [pivot, ray, e, chart] using line_through s o p hs hop hos hps

end Impl.Applications.Wolff.ProjectiveEncoding.Normalization
