import BktEstimate.Specs.WolffEncoding
import BktEstimate.Impl.Applications.Wolff.AffineGeometry.Main

namespace Impl.Applications.Wolff.ProjectiveEncoding.Parameters

open Specs.MainStatement Specs.WolffGeometry Specs.WolffEncoding
open Impl.Applications.Wolff.AffineGeometry.Main (line_eq)
open Classical

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

private theorem on_ray (e : Frame F) (x y z u v w r : F) :
    e.pt (x + u * r) (y + v * r) (z + w * r) ∈ ray e.pt x y z u v w :=
  Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩

private theorem stem_parameters (e : Frame F) (t : Line F) (ht : IsLine3 t)
    (hj : Joins (baseA e) (baseB e) t) (hd : Disjoint t (pivot e)) :
    ∃ p : Stem F, t = stemLine e p := by
  obtain ⟨⟨a, hat, ha⟩, ⟨b, hbt, hb⟩⟩ := hj
  simp only [baseA, baseB, ray, Finset.mem_image, Finset.mem_univ, true_and,
    zero_add, zero_mul, one_mul, add_zero] at ha hb
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  have hx : x ≠ 0 := by
    rintro rfl
    exact Finset.disjoint_left.mp hd hat (by
      simpa [pivot] using on_ray e 0 0 0 0 0 1 0)
  have hy : y ≠ 0 := by
    rintro rfl
    exact Finset.disjoint_left.mp hd hbt (by
      simpa [pivot] using on_ray e 0 0 0 0 0 1 1)
  refine ⟨⟨x, y, hx, hy⟩, line_eq _ _ _ _ ht
    (e.straight x 0 0 (-x) y 1 (.inr (.inr one_ne_zero))) ?_ hat hbt ?_ ?_⟩
  · exact fun he => hx (e.inj he).1
  · simpa [stemLine] using on_ray e x 0 0 (-x) y 1 0
  · simpa [stemLine] using on_ray e x 0 0 (-x) y 1 1

/-- The direction is obtained from a genuine hit, so its height component may vanish. -/
private theorem bristle_parameters (e : Frame F) (h : Line F) (hh : IsLine3 h)
    (hp : Meets h (pivot e)) (ha : Disjoint h (baseA e)) (hb : Disjoint h (baseB e))
    (p : Stem F) (hit : Meets h (stemLine e p)) :
    ∃ d : Bristle F, h = bristleLine e d := by
  obtain ⟨a, hah, hap⟩ := hp
  simp only [pivot, ray, Finset.mem_image, Finset.mem_univ, true_and,
    zero_add, zero_mul, one_mul] at hap
  obtain ⟨z, rfl⟩ := hap
  have hz : z ≠ 0 := by
    rintro rfl
    exact Finset.disjoint_left.mp ha hah (by
      simpa [baseA] using on_ray e 0 0 0 1 0 0 0)
  have hz1 : z ≠ 1 := by
    rintro rfl
    exact Finset.disjoint_left.mp hb hah (by
      simpa [baseB] using on_ray e 0 0 1 0 1 0 0)
  obtain ⟨b, hbh, hbt⟩ := hit
  simp only [stemLine, ray, Finset.mem_image, Finset.mem_univ, true_and,
    zero_add, one_mul] at hbt
  obtain ⟨t, rfl⟩ := hbt
  have ht : t ≠ 0 := by
    rintro rfl
    exact Finset.disjoint_left.mp ha hbh (by
      simpa [baseA] using on_ray e 0 0 0 1 0 0 p.x)
  have ht1 : t ≠ 1 := by
    rintro rfl
    exact Finset.disjoint_left.mp hb hbh (by
      simpa [baseB] using on_ray e 0 0 1 0 1 0 p.y)
  let u := p.x + -p.x * t
  let v := p.y * t
  have hu : u ≠ 0 := by
    have he : u = p.x * (1 - t) := by
      rw [mul_sub, mul_one, sub_eq_add_neg]
      simp [u]
    rw [he]
    exact mul_ne_zero p.hx (sub_ne_zero.mpr (Ne.symm ht1))
  have hv : v ≠ 0 := mul_ne_zero p.hy ht
  refine ⟨⟨u, v, z, t - z, hu, hv, hz, hz1⟩, line_eq _ _ _ _ hh
    (e.straight 0 0 z u v (t - z) (.inl hu)) ?_ hah hbh ?_ ?_⟩
  · exact fun he => hu (e.inj he).1.symm
  · simpa [bristleLine] using on_ray e 0 0 z u v (t - z) 0
  · simpa [bristleLine, u, v] using on_ray e 0 0 z u v (t - z) 1

theorem chart_parameters (e : Frame F) (S H : Family F)
    (c : Chart (baseA e) (baseB e) (pivot e) S H) :
    (∀ t ∈ S, ∃ p : Stem F, t = stemLine e p) ∧
    (∀ h ∈ H, ∃ d : Bristle F, h = bristleLine e d) := by
  have stems : ∀ t ∈ S, ∃ p : Stem F, t = stemLine e p := by
    intro t ht
    exact stem_parameters e t (c.left t ht) (c.stems t ht).1 (c.stems t ht).2
  refine ⟨stems, ?_⟩
  intro h hh
  obtain ⟨hp, ha, hb⟩ := c.bristles h hh
  obtain ⟨t, ht⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (c.witnesses h hh))
  obtain ⟨htS, hit⟩ := Finset.mem_filter.mp ht
  obtain ⟨p, rfl⟩ := stems t htS
  exact bristle_parameters e h (c.right h hh) hp ha hb p hit

end Impl.Applications.Wolff.ProjectiveEncoding.Parameters
