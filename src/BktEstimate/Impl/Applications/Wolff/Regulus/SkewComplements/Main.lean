import BktEstimate.Specs.WolffRegulus
import BktEstimate.Impl.Applications.Wolff.AffineGeometry.Main
import Mathlib.LinearAlgebra.Prod

/-! Complementary homogeneous lifts for the skew case of BKT Lemma 8.2. -/
namespace Impl.Applications.Wolff.Regulus.SkewComplements.Main

open Specs.MainStatement Specs.WolffGeometry Specs.WolffRegulus
open Impl.Applications.Wolff.AffineGeometry.Main (line_card)

variable {F : Type} [Field F]

theorem line_lift [Fintype F] [DecidableEq F] (a : Line F) (ha : IsLine3 a) :
    ∃ f : Row2 F →ₗ[F] Hom4 F, CoversLift a f := by
  obtain ⟨p, v, _, rfl⟩ := ha
  let f : Row2 F →ₗ[F] Hom4 F :=
    { toFun := fun u => (u.1 • p + u.2 • v, u.1)
      map_add' := by
        intro u w
        simp only [Prod.fst_add, Prod.snd_add, add_smul, Prod.mk_add_mk, add_add_add_comm]
      map_smul' := by
        intro r u
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul, RingHom.id_apply,
          Prod.smul_mk, smul_add] }
  refine ⟨f, ?_⟩
  intro x hx
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
  exact ⟨(1, t), by simp [f]⟩

/-- Restrict a homogeneous functional to the affine chart. -/
private theorem chart_formula (φ : Hom4 F →ₗ[F] F) (x : Point F) (s : F) :
    φ (x, s) = (∑ i, φ (Pi.single i 1, 0) * x i) + s * φ (0, 1) := by
  have he : (x, s) = (∑ i, x i • ((Pi.single i 1, 0) : Hom4 F)) +
      s • ((0, 1) : Hom4 F) := by
    apply Prod.ext
    · funext j
      simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum]
  rw [he, map_add, map_sum]
  simp only [map_smul, smul_eq_mul, mul_comm]

/-- A proper range would cut out a common affine plane. Coverage of each
line suffices, without any hypotheses about the rest of either image. -/
theorem skew_complements [Fintype F] [DecidableEq F] (a b : Line F)
    (ha : IsLine3 a) (_hb : IsLine3 b) (hab : Skew a b)
    (f g : Row2 F →ₗ[F] Hom4 F) (hf : CoversLift a f) (hg : CoversLift b g) :
    Function.Bijective (fun p : Block2 F => f p.1 + g p.2) := by
  let T := f.coprod g
  change Function.Bijective T
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, ?_⟩
  · apply LinearMap.range_eq_top.mp
    by_contra hproper
    obtain ⟨φ, hφ, hker⟩ :=
      (LinearMap.range T).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hproper)
    let n : Point F := fun i => φ (Pi.single i 1, 0)
    let d := -φ (0, 1)
    let π := Finset.univ.filter (fun x : Point F => (∑ i, n i * x i) = d)
    have mem : ∀ x : Point F, (x, (1 : F)) ∈ LinearMap.range T → x ∈ π := by
      intro x hx
      have hzero : φ (x, 1) = 0 := LinearMap.mem_ker.mp (hker hx)
      rw [chart_formula, one_mul] at hzero
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq_neg_of_add_eq_zero_left hzero⟩
    have haπ : a ⊆ π := by
      intro x hx
      obtain ⟨u, hu⟩ := hf x hx
      exact mem x ⟨(u, 0), by simp [T, hu]⟩
    have hbπ : b ⊆ π := by
      intro x hx
      obtain ⟨u, hu⟩ := hg x hx
      exact mem x ⟨(0, u), by simp [T, hu]⟩
    have hn : n ≠ 0 := by
      intro hzero
      obtain ⟨x, hx⟩ := Finset.card_pos.mp
        (show 0 < a.card by rw [line_card _ ha]; exact Fintype.card_pos)
      have hd : (∑ i, n i * x i) = -φ (0, 1) := (Finset.mem_filter.mp (haπ hx)).2
      have hc : φ (0, 1) = 0 := by simpa [hzero, eq_comm] using hd
      apply hφ
      apply LinearMap.ext
      rintro ⟨y, s⟩
      rw [chart_formula]
      change (∑ i, n i * y i) + s * φ (0, 1) = 0
      simp [hzero, hc]
    exact hab.2 ⟨π, ⟨n, d, hn, rfl⟩, haπ, hbπ⟩
  · simp only [Block2, Row2, Hom4, Point, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, pow_succ, pow_zero, one_mul, mul_assoc]

end Impl.Applications.Wolff.Regulus.SkewComplements.Main

