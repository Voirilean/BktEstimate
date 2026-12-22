import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic
import BktEstimate.Specs.MainStatement
import BktEstimate.Impl.Combinatorics.SumsetFoundations
import BktEstimate.Impl.Incidence.ProjectiveGrid
import BktEstimate.Impl.Incidence.PopularityTwoBushes

/-!
# Collinear triple extraction after vertical rescaling

Bourgain--Katz--Tao, Section 6, equation (15).  Starting from a normalized
grid `Pimg ⊆ A × B`, a family `L1` of non-horizontal lines which is popular
(`Ω(N^{1/2-K₁ε})` points each) and two heights `b0 ≠ b1 ∈ B` met by
`Ω(N^{1-K₁ε})` lines of `L1`, we apply the vertical rescaling of `C06B`
to send `b0,b1` to `0,1`.  The image `B'` of `B` has the same cardinality
and contains `0` and `1`.  Each admissible line has one point in each of
the rows `0,1`, and at most one point in every row, so it contributes
`Ω(N^{1/2-K₁ε})` points with height `t ≠ 0,1`.  The map
`(p,l) ↦ (t(p), x₀(l), x₁(l))` is injective (three collinear points
determine the line, two points determine the non-horizontal line and the
row is unique), and `t(p) = (1-t)x₀ + t x₁` lies in `A`.  This yields

  |{(t,x₀,x₁) ∈ B' × A × A : (1-t)x₀ + t x₁ ∈ A, t ≠ 0,1}| ≳ N^{3/2-K₂ε}.
-/

set_option maxHeartbeats 2000000

namespace Impl.CollinearTriples.TripleCount

open Classical
open Specs.MainStatement
open Impl.Incidence.ProjectiveGrid (affinePt projPt100)

noncomputable section

/-- Equation (15): the collinear triple lower bound in the rescaled grid. -/
def Statement : Prop :=
  ∃ (C K₁ K₂ c : ℝ), 0 < C ∧ 0 < K₁ ∧ 0 < K₂ ∧ 0 < c ∧
    ∀ (ε : ℝ), 0 < ε → ε ≤ (1 : ℝ) / (4 * K₂) →
      ∃ (N₀ : ℝ), 1 < N₀ ∧
        ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F]
          (N : ℝ) (A B : Finset F) (Pimg : Finset (ProjPoint F))
          (L1 : Finset (ProjLine F)) (b0 b1 : F),
          N₀ ≤ N →
          (∀ p ∈ Pimg, ∃ a ∈ A, ∃ b ∈ B,
            p = affinePt a b) →
          (A.card : ℝ) ≤ C * N ^ ((1 : ℝ) / 2 + ε) →
          (B.card : ℝ) ≤ C * N ^ ((1 : ℝ) / 2 + ε) →
          b0 ∈ B → b1 ∈ B → b0 ≠ b1 →
          (∀ l ∈ L1, ¬ projIncident (projPt100 F) l) →
          (∀ l ∈ L1, c * N ^ ((1 : ℝ) / 2 - K₁ * ε) ≤
            (Pimg.filter fun p => projIncident p l).card) →
          c * N ^ ((1 : ℝ) - K₁ * ε) ≤
            ((L1.filter fun l =>
              (∃ p ∈ Pimg, ∃ x : F,
                p = affinePt x b0 ∧ projIncident p l) ∧
              (∃ p ∈ Pimg, ∃ x : F,
                p = affinePt x b1 ∧ projIncident p l)).card : ℝ) →
          ∃ (B' : Finset F) (T : Finset (F × F × F)),
            B'.card = B.card ∧ 0 ∈ B' ∧ 1 ∈ B' ∧
            T ⊆ B' ×ˢ (A ×ˢ A) ∧
            (c / 32) * N ^ ((3 : ℝ) / 2 - K₂ * ε) ≤ (T.card : ℝ) ∧
            (∀ q ∈ T,
              q.1 ≠ 0 ∧ q.1 ≠ 1 ∧
              (1 - q.1) * q.2.1 + q.1 * q.2.2 ∈ A)

theorem triple_count : Statement := by
  classical
  refine ⟨1, 20, 40, (1 : ℝ) / 16, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_⟩
  intro ε hεpos hεle
  norm_num at hεle
  let N₀ : ℝ := (2 : ℝ) ^ (40 : ℕ)
  have hN₀gt1 : 1 < N₀ := by norm_num [N₀]
  refine ⟨N₀, hN₀gt1, ?_⟩
  intro F _ _ _ N A B Pimg L1 b0 b1 hN hgrid hAcard hBcard hb0B hb1B hb0b1
    hnonhoriz hpop hlinecount
  have hNgt1 : 1 < N := lt_of_lt_of_le hN₀gt1 hN
  have hNge1 : (1 : ℝ) ≤ N := le_of_lt hNgt1
  have hNpos : 0 < N := by linarith
  have hden : b1 - b0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hb0b1)
  letI : Nonempty (ProjPoint F) := ⟨projPt100 F⟩
  letI : Nonempty (ProjLine F) := ⟨(projPt100 F : ProjLine F)⟩

  -- The vertical rescaling sends b0 to 0 and b1 to 1.
  let g : F → F := fun y => (y - b0) / (b1 - b0)
  let B' : Finset F := B.image g
  have hg_inj : Function.Injective g := by
    intro y₁ y₂ hy
    dsimp [g] at hy
    rw [div_eq_div_iff hden hden] at hy
    have hsub : y₁ - b0 = y₂ - b0 := mul_right_cancel₀ hden hy
    have hsub' : y₁ + (-b0) = y₂ + (-b0) := by simpa [sub_eq_add_neg] using hsub
    exact add_right_cancel hsub'
  have hB'card : B'.card = B.card := by
    dsimp [B']
    exact Finset.card_image_of_injective B hg_inj
  have h0B' : (0 : F) ∈ B' := by
    dsimp [B', g]
    refine Finset.mem_image.mpr ⟨b0, hb0B, ?_⟩
    field_simp [hden]
  have h1B' : (1 : F) ∈ B' := by
    dsimp [B', g]
    refine Finset.mem_image.mpr ⟨b1, hb1B, ?_⟩
    field_simp [hden]
  obtain ⟨τ_P, τ_L, hinc, hτp100, hτp010, hτaff⟩ :=
    Impl.Incidence.ProjectiveGrid.affine_vertical_rescale b0 b1 hb0b1
  let P0 : Finset (ProjPoint F) := Pimg.image τ_P

  -- The filtered line family: only lines meeting both chosen heights.
  let meetsB0 : ProjLine F → Prop := fun l =>
    ∃ p ∈ Pimg, ∃ x : F,
      p = affinePt x b0 ∧ projIncident p l
  let meetsB1 : ProjLine F → Prop := fun l =>
    ∃ p ∈ Pimg, ∃ x : F,
      p = affinePt x b1 ∧ projIncident p l
  let L1f : Finset (ProjLine F) := L1.filter fun l => meetsB0 l ∧ meetsB1 l
  have hL1f_card : ((1 : ℝ) / 16) * N ^ ((1 : ℝ) - 20 * ε) ≤
      (L1f.card : ℝ) := by
    simpa [L1f, meetsB0, meetsB1] using hlinecount
  have hL1f_sub : L1f ⊆ L1 := by
    intro l hl
    exact (Finset.mem_filter.mp hl).1
  let L' : Finset (ProjLine F) := L1f.image τ_L

  -- Every point of P0 has abscissa in A and height in B'.
  have hP0repr : ∀ p ∈ P0, ∃ x : F, ∃ t : F,
      x ∈ A ∧ t ∈ B' ∧ p = affinePt x t := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    rcases hgrid q hq with ⟨x, hxA, b, hbB, hqeq⟩
    refine ⟨x, g b, hxA, ?_, ?_⟩
    · dsimp [B']
      exact Finset.mem_image.mpr ⟨b, hbB, rfl⟩
    · rw [hqeq]
      simpa [g] using hτaff x b
  let xOf : ProjPoint F → F := fun p =>
    if hp : p ∈ P0 then Classical.choose (hP0repr p hp) else Classical.arbitrary F
  let tOf : ProjPoint F → F := fun p =>
    if hp : p ∈ P0 then
      Classical.choose (Classical.choose_spec (hP0repr p hp))
    else Classical.arbitrary F
  have hxOf_mem : ∀ p ∈ P0, xOf p ∈ A := by
    intro p hp
    dsimp [xOf]
    rw [dif_pos hp]
    exact (Classical.choose_spec (Classical.choose_spec (hP0repr p hp))).1
  have htOf_mem : ∀ p ∈ P0, tOf p ∈ B' := by
    intro p hp
    dsimp [tOf]
    rw [dif_pos hp]
    exact (Classical.choose_spec (Classical.choose_spec (hP0repr p hp))).2.1
  have hrepr_eq : ∀ p ∈ P0,
      p = affinePt (xOf p) (tOf p) := by
    intro p hp
    dsimp [xOf, tOf]
    rw [dif_pos hp, dif_pos hp]
    exact (Classical.choose_spec (Classical.choose_spec (hP0repr p hp))).2.2

  -- Rescaled lines are still non-horizontal.
  have hnonhoriz' : ∀ l ∈ L',
      ¬ projIncident (projPt100 F) l := by
    intro l hl
    rcases Finset.mem_image.mp hl with ⟨l0, hl0, rfl⟩
    have h0 := hnonhoriz l0 (hL1f_sub hl0)
    have hiff : projIncident (projPt100 F) (τ_L l0) ↔
        projIncident (projPt100 F) l0 := by
      simpa [hτp100] using hinc (projPt100 F) l0
    exact fun hc => h0 (hiff.mp hc)

  -- Unique witnesses at heights 0 and 1 for each rescaled line.
  let meets0 : ProjLine F → Prop := fun l =>
    ∃ p ∈ P0, ∃ x : F,
      p = affinePt x 0 ∧ projIncident p l
  let meets1 : ProjLine F → Prop := fun l =>
    ∃ p ∈ P0, ∃ x : F,
      p = affinePt x 1 ∧ projIncident p l
  have hmeets0 : ∀ l ∈ L', meets0 l := by
    intro l hl
    rcases Finset.mem_image.mp hl with ⟨l0, hl0, rfl⟩
    rcases (Finset.mem_filter.mp hl0).2.1 with ⟨q, hq, x, hqx, hqinc⟩
    refine ⟨τ_P q, Finset.mem_image.mpr ⟨q, hq, rfl⟩, x, ?_, ?_⟩
    · rw [hqx, hτaff]
      simp [hden]
    · exact (hinc q l0).mpr hqinc
  have hmeets1 : ∀ l ∈ L', meets1 l := by
    intro l hl
    rcases Finset.mem_image.mp hl with ⟨l0, hl0, rfl⟩
    rcases (Finset.mem_filter.mp hl0).2.2 with ⟨q, hq, x, hqx, hqinc⟩
    refine ⟨τ_P q, Finset.mem_image.mpr ⟨q, hq, rfl⟩, x, ?_, ?_⟩
    · rw [hqx, hτaff]
      simp [hden]
    · exact (hinc q l0).mpr hqinc
  let p0Of : ProjLine F → ProjPoint F := fun l =>
    if hl : l ∈ L' then Classical.choose (hmeets0 l hl)
    else Classical.arbitrary (ProjPoint F)
  let p1Of : ProjLine F → ProjPoint F := fun l =>
    if hl : l ∈ L' then Classical.choose (hmeets1 l hl)
    else Classical.arbitrary (ProjPoint F)
  let x0Of : ProjLine F → F := fun l => xOf (p0Of l)
  let x1Of : ProjLine F → F := fun l => xOf (p1Of l)
  have hp0Of_mem : ∀ l ∈ L', p0Of l ∈ P0 := by
    intro l hl
    dsimp [p0Of]
    rw [dif_pos hl]
    exact (Classical.choose_spec (hmeets0 l hl)).1
  have hp1Of_mem : ∀ l ∈ L', p1Of l ∈ P0 := by
    intro l hl
    dsimp [p1Of]
    rw [dif_pos hl]
    exact (Classical.choose_spec (hmeets1 l hl)).1
  have hp0Of_eq : ∀ l ∈ L',
      p0Of l = affinePt (x0Of l) 0 := by
    intro l hl
    dsimp [p0Of, x0Of]
    rw [dif_pos hl]
    have hp : (Classical.choose (hmeets0 l hl)) ∈ P0 :=
      (Classical.choose_spec (hmeets0 l hl)).1
    have hrepr := hrepr_eq (Classical.choose (hmeets0 l hl)) hp
    rcases (Classical.choose_spec (hmeets0 l hl)).2 with ⟨x, hxeq, hxinc⟩
    have hpt : affinePt
          (xOf (Classical.choose (hmeets0 l hl)))
          (tOf (Classical.choose (hmeets0 l hl))) =
        affinePt x 0 := by
      rw [← hrepr, hxeq]
    have hpair := Impl.Incidence.ProjectiveGrid.affinePt_injective hpt
    calc
      (Classical.choose (hmeets0 l hl)) = affinePt x 0 := hxeq
      _ = affinePt (xOf (Classical.choose (hmeets0 l hl))) 0 := by
        rw [hpair.1]
  have hp1Of_eq : ∀ l ∈ L',
      p1Of l = affinePt (x1Of l) 1 := by
    intro l hl
    dsimp [p1Of, x1Of]
    rw [dif_pos hl]
    have hp : (Classical.choose (hmeets1 l hl)) ∈ P0 :=
      (Classical.choose_spec (hmeets1 l hl)).1
    have hrepr := hrepr_eq (Classical.choose (hmeets1 l hl)) hp
    rcases (Classical.choose_spec (hmeets1 l hl)).2 with ⟨x, hxeq, hxinc⟩
    have hpt : affinePt
          (xOf (Classical.choose (hmeets1 l hl)))
          (tOf (Classical.choose (hmeets1 l hl))) =
        affinePt x 1 := by
      rw [← hrepr, hxeq]
    have hpair := Impl.Incidence.ProjectiveGrid.affinePt_injective hpt
    calc
      (Classical.choose (hmeets1 l hl)) = affinePt x 1 := hxeq
      _ = affinePt (xOf (Classical.choose (hmeets1 l hl))) 1 := by
        rw [hpair.1]
  have hx0Of_mem : ∀ l ∈ L', x0Of l ∈ A := by
    intro l hl
    dsimp [x0Of]
    exact hxOf_mem (p0Of l) (hp0Of_mem l hl)
  have hx1Of_mem : ∀ l ∈ L', x1Of l ∈ A := by
    intro l hl
    dsimp [x1Of]
    exact hxOf_mem (p1Of l) (hp1Of_mem l hl)
  have hp0Of_inc : ∀ l ∈ L', projIncident (p0Of l) l := by
    intro l hl
    dsimp [p0Of]
    rw [dif_pos hl]
    rcases (Classical.choose_spec (hmeets0 l hl)).2 with ⟨x, hxeq, hxinc⟩
    exact hxinc
  have hp1Of_inc : ∀ l ∈ L', projIncident (p1Of l) l := by
    intro l hl
    dsimp [p1Of]
    rw [dif_pos hl]
    rcases (Classical.choose_spec (hmeets1 l hl)).2 with ⟨x, hxeq, hxinc⟩
    exact hxinc

  -- N^{1/4} ≥ 1024, hence every popular line has at least 64 points.
  have hbase : ((2 : ℝ) ^ (40 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) =
      (2 : ℝ) ^ (10 : ℕ) := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2) 40 ((1 : ℝ) / 4)]
    norm_num
  have hN14 : (1024 : ℝ) ≤ N ^ ((1 : ℝ) / 4) := by
    have h := Real.rpow_le_rpow (by norm_num [N₀] : (0 : ℝ) ≤ N₀) hN
      (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 4)
    dsimp [N₀] at h
    rw [hbase] at h
    norm_num at h
    exact h
  have hexp14 : (1 : ℝ) / 4 ≤ (1 : ℝ) / 2 - 20 * ε := by
    nlinarith [hεle]
  have hpow14 : N ^ ((1 : ℝ) / 4) ≤ N ^ ((1 : ℝ) / 2 - 20 * ε) :=
    Real.rpow_le_rpow_of_exponent_le hNge1 hexp14
  have hm_ge4 : (4 : ℝ) ≤ ((1 : ℝ) / 16) * N ^ ((1 : ℝ) / 2 - 20 * ε) := by
    have h1 : (1024 : ℝ) ≤ N ^ ((1 : ℝ) / 2 - 20 * ε) := le_trans hN14 hpow14
    nlinarith

  -- Incidence counts are preserved by the rescaling.
  have hdeg_eq : ∀ l0 ∈ L1,
      (P0.filter fun p => projIncident p (τ_L l0)).card =
        (Pimg.filter fun p => projIncident p l0).card := by
    intro l0 hl0
    have hset : (Pimg.filter fun p => projIncident p l0).image τ_P =
        P0.filter fun p => projIncident p (τ_L l0) := by
      ext p
      constructor
      · intro hp
        rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
        have hq' := Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨q, hq'.1, rfl⟩, (hinc q l0).mpr hq'.2⟩
      · intro hp
        have hp' := Finset.mem_filter.mp hp
        rcases Finset.mem_image.mp hp'.1 with ⟨q, hq, rfl⟩
        exact Finset.mem_image.mpr
          ⟨q, Finset.mem_filter.mpr ⟨hq, (hinc q l0).mp hp'.2⟩, rfl⟩
    rw [← hset]
    exact Finset.card_image_of_injective _ τ_P.injective

  let GoodPred : ProjPoint F → ProjLine F → Prop := fun p l =>
    projIncident p l ∧ tOf p ≠ 0 ∧ tOf p ≠ 1

  -- Each admissible line contributes at least half of its points.
  have hline_dom : ∀ l ∈ L',
      ((1 : ℝ) / 16) * N ^ ((1 : ℝ) / 2 - 20 * ε) / 2 ≤
        ((P0.filter fun p => GoodPred p l).card : ℝ) := by
    intro l hl
    rcases Finset.mem_image.mp hl with ⟨l0, hl0f, rfl⟩
    have hl0 : l0 ∈ L1 := (Finset.mem_filter.mp hl0f).1
    have hdeg : ((1 : ℝ) / 16) * N ^ ((1 : ℝ) / 2 - 20 * ε) ≤
        ((P0.filter fun p => projIncident p (τ_L l0)).card : ℝ) := by
      rw [hdeg_eq l0 hl0]
      exact hpop l0 hl0
    let Z0 : Finset (ProjPoint F) :=
      P0.filter fun p => projIncident p (τ_L l0) ∧ tOf p = 0
    let Z1 : Finset (ProjPoint F) :=
      P0.filter fun p => projIncident p (τ_L l0) ∧ tOf p = 1
    have hZ0card : Z0.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro p hp q hq
      have hp' := Finset.mem_filter.mp hp
      have hq' := Finset.mem_filter.mp hq
      have hreprp := hrepr_eq p hp'.1
      have hreprq := hrepr_eq q hq'.1
      have hpinc : projIncident (affinePt (xOf p) 0) (τ_L l0) := by
        have htmp : projIncident p (τ_L l0) := hp'.2.1
        rw [hreprp, hp'.2.2] at htmp
        exact htmp
      have hqinc : projIncident (affinePt (xOf q) 0) (τ_L l0) := by
        have htmp : projIncident q (τ_L l0) := hq'.2.1
        rw [hreprq, hq'.2.2] at htmp
        exact htmp
      have hx : xOf p = xOf q :=
        Impl.Incidence.ProjectiveGrid.nonhoriz_line_at_most_one_on_row (τ_L l0) (xOf p) (xOf q) 0
          (hnonhoriz' (τ_L l0) hl) hpinc hqinc
      calc
        p = affinePt (xOf p) (tOf p) := hreprp
        _ = affinePt (xOf p) 0 := by rw [hp'.2.2]
        _ = affinePt (xOf q) 0 := by rw [hx]
        _ = affinePt (xOf q) (tOf q) := by rw [hq'.2.2]
        _ = q := hreprq.symm
    have hZ1card : Z1.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro p hp q hq
      have hp' := Finset.mem_filter.mp hp
      have hq' := Finset.mem_filter.mp hq
      have hreprp := hrepr_eq p hp'.1
      have hreprq := hrepr_eq q hq'.1
      have hpinc : projIncident (affinePt (xOf p) 1) (τ_L l0) := by
        have htmp : projIncident p (τ_L l0) := hp'.2.1
        rw [hreprp, hp'.2.2] at htmp
        exact htmp
      have hqinc : projIncident (affinePt (xOf q) 1) (τ_L l0) := by
        have htmp : projIncident q (τ_L l0) := hq'.2.1
        rw [hreprq, hq'.2.2] at htmp
        exact htmp
      have hx : xOf p = xOf q :=
        Impl.Incidence.ProjectiveGrid.nonhoriz_line_at_most_one_on_row (τ_L l0) (xOf p) (xOf q) 1
          (hnonhoriz' (τ_L l0) hl) hpinc hqinc
      calc
        p = affinePt (xOf p) (tOf p) := hreprp
        _ = affinePt (xOf p) 1 := by rw [hp'.2.2]
        _ = affinePt (xOf q) 1 := by rw [hx]
        _ = affinePt (xOf q) (tOf q) := by rw [hq'.2.2]
        _ = q := hreprq.symm
    let Bad : Finset (ProjPoint F) :=
      P0.filter fun p => projIncident p (τ_L l0) ∧ (tOf p = 0 ∨ tOf p = 1)
    have hBad_sub : Bad ⊆ Z0 ∪ Z1 := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      rcases hp'.2.2 with ht | ht
      · exact Finset.mem_union.mpr
          (Or.inl (Finset.mem_filter.mpr ⟨hp'.1, hp'.2.1, ht⟩))
      · exact Finset.mem_union.mpr
          (Or.inr (Finset.mem_filter.mpr ⟨hp'.1, hp'.2.1, ht⟩))
    have hBad : Bad.card ≤ 2 := by
      calc
        Bad.card ≤ (Z0 ∪ Z1).card := Finset.card_le_card hBad_sub
        _ ≤ Z0.card + Z1.card := Finset.card_union_le _ _
        _ ≤ 2 := by omega
    let All : Finset (ProjPoint F) :=
      P0.filter fun p => projIncident p (τ_L l0)
    have hcover : All ⊆ (P0.filter fun p => GoodPred p (τ_L l0)) ∪ Bad := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      by_cases h0 : tOf p = 0
      · exact Finset.mem_union.mpr (Or.inr
          (Finset.mem_filter.mpr ⟨hp'.1, hp'.2, Or.inl h0⟩))
      · by_cases h1 : tOf p = 1
        · exact Finset.mem_union.mpr (Or.inr
            (Finset.mem_filter.mpr ⟨hp'.1, hp'.2, Or.inr h1⟩))
        · exact Finset.mem_union.mpr (Or.inl
            (Finset.mem_filter.mpr ⟨hp'.1, hp'.2, h0, h1⟩))
    have hcardcover : All.card ≤ (P0.filter fun p => GoodPred p (τ_L l0)).card + 2 := by
      calc
        All.card ≤ ((P0.filter fun p => GoodPred p (τ_L l0)) ∪ Bad).card :=
          Finset.card_le_card hcover
        _ ≤ (P0.filter fun p => GoodPred p (τ_L l0)).card + Bad.card :=
          Finset.card_union_le _ _
        _ ≤ (P0.filter fun p => GoodPred p (τ_L l0)).card + 2 := by omega
    have hcardcoverR : (All.card : ℝ) ≤
        ((P0.filter fun p => GoodPred p (τ_L l0)).card : ℝ) + 2 := by
      exact_mod_cast hcardcover
    have hAll : All.card = (P0.filter fun p => projIncident p (τ_L l0)).card := rfl
    have hdeg' : ((1 : ℝ) / 16) * N ^ ((1 : ℝ) / 2 - 20 * ε) ≤ (All.card : ℝ) := by
      simpa [hAll] using hdeg
    have hmhalf : ((1 : ℝ) / 16) * N ^ ((1 : ℝ) / 2 - 20 * ε) / 2 ≤
        ((1 : ℝ) / 16) * N ^ ((1 : ℝ) / 2 - 20 * ε) - 2 := by
      linarith [hm_ge4]
    linarith

  -- Cardinality of the domain of pointed lines.
  have hDom_card : ∀ (Q : Finset (ProjPoint F)) (T : Finset (ProjLine F)),
      ((Q.product T).filter fun pl => GoodPred pl.1 pl.2).card =
        ∑ l in T, (Q.filter fun p => GoodPred p l).card := by
    intro Q T
    calc
      ((Q.product T).filter fun pl => GoodPred pl.1 pl.2).card =
          ∑ x in (Q.product T).filter (fun pl => GoodPred pl.1 pl.2), (1 : ℕ) := by
        rw [Finset.card_eq_sum_ones]
      _ = ∑ x in Q.product T, if GoodPred x.1 x.2 then (1 : ℕ) else 0 := by
        rw [Finset.sum_filter]
      _ = ∑ p in Q, ∑ l in T, if GoodPred p l then (1 : ℕ) else 0 := by
        exact Finset.sum_product' Q T (fun p l => if GoodPred p l then (1 : ℕ) else 0)
      _ = ∑ l in T, ∑ p in Q, if GoodPred p l then (1 : ℕ) else 0 := by
        rw [Finset.sum_comm]
      _ = ∑ l in T, (Q.filter fun p => GoodPred p l).card := by
        apply Finset.sum_congr rfl
        intro l hl
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  let Dom : Finset (ProjPoint F × ProjLine F) :=
    (P0.product L').filter fun pl => GoodPred pl.1 pl.2
  have hDomR : (L'.card : ℝ) *
        (((1 : ℝ) / 16) * N ^ ((1 : ℝ) / 2 - 20 * ε) / 2) ≤
      (Dom.card : ℝ) := by
    have hsum : (L'.card : ℝ) *
          (((1 : ℝ) / 16) * N ^ ((1 : ℝ) / 2 - 20 * ε) / 2) ≤
        ∑ l in L', ((P0.filter fun p => GoodPred p l).card : ℝ) := by
      calc
        (L'.card : ℝ) * (((1 : ℝ) / 16) * N ^ ((1 : ℝ) / 2 - 20 * ε) / 2) =
            ∑ l in L', (((1 : ℝ) / 16) * N ^ ((1 : ℝ) / 2 - 20 * ε) / 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ l in L', ((P0.filter fun p => GoodPred p l).card : ℝ) := by
          apply Finset.sum_le_sum
          intro l hl
          exact hline_dom l hl
    rw [show Dom.card = ∑ l in L', (P0.filter fun p => GoodPred p l).card from hDom_card P0 L']
    simp only [Nat.cast_sum]
    exact hsum
  have hDom_lower : ((1 : ℝ) / 512) * N ^ ((3 : ℝ) / 2 - 40 * ε) ≤
      (Dom.card : ℝ) := by
    have hL'card : L'.card = L1f.card := by
      dsimp [L']
      exact Finset.card_image_of_injective _ τ_L.injective
    have hprod : ((1 : ℝ) / 16) * N ^ ((1 : ℝ) - 20 * ε) *
          (((1 : ℝ) / 16) * N ^ ((1 : ℝ) / 2 - 20 * ε) / 2) ≤
        (L'.card : ℝ) * (((1 : ℝ) / 16) * N ^ ((1 : ℝ) / 2 - 20 * ε) / 2) := by
      apply mul_le_mul_of_nonneg_right
      · rw [hL'card]
        exact hL1f_card
      · positivity
    have hpowprod : N ^ ((1 : ℝ) - 20 * ε) * N ^ ((1 : ℝ) / 2 - 20 * ε) =
        N ^ ((3 : ℝ) / 2 - 40 * ε) := by
      rw [← Real.rpow_add hNpos]
      congr 1
      ring
    have hconst : ((1 : ℝ) / 16) * N ^ ((1 : ℝ) - 20 * ε) *
          (((1 : ℝ) / 16) * N ^ ((1 : ℝ) / 2 - 20 * ε) / 2) =
        ((1 : ℝ) / 512) * N ^ ((3 : ℝ) / 2 - 40 * ε) := by
      rw [← hpowprod]
      ring
    calc
      ((1 : ℝ) / 512) * N ^ ((3 : ℝ) / 2 - 40 * ε) =
          ((1 : ℝ) / 16) * N ^ ((1 : ℝ) - 20 * ε) *
            (((1 : ℝ) / 16) * N ^ ((1 : ℝ) / 2 - 20 * ε) / 2) := hconst.symm
      _ ≤ (L'.card : ℝ) * (((1 : ℝ) / 16) * N ^ ((1 : ℝ) / 2 - 20 * ε) / 2) := hprod
      _ ≤ (Dom.card : ℝ) := hDomR

  -- The map (p,l) ↦ (t(p), x₀(l), x₁(l)) is injective on the domain.
  let Fmap : ProjPoint F × ProjLine F → F × F × F := fun pl =>
    (tOf pl.1, x0Of pl.2, x1Of pl.2)
  let T : Finset (F × F × F) := Dom.image Fmap
  have hF_inj : Set.InjOn Fmap (↑Dom : Set (ProjPoint F × ProjLine F)) := by
    intro a ha b hb heq
    rcases a with ⟨p, l⟩
    rcases b with ⟨p', l'⟩
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    have hp : p ∈ P0 := (Finset.mem_product.mp ha'.1).1
    have hl : l ∈ L' := (Finset.mem_product.mp ha'.1).2
    have hp' : p' ∈ P0 := (Finset.mem_product.mp hb'.1).1
    have hl' : l' ∈ L' := (Finset.mem_product.mp hb'.1).2
    have ht_eq : tOf p = tOf p' := by
      simpa [Fmap] using congrArg (fun q : F × F × F => q.1) heq
    have hx0eq : x0Of l = x0Of l' := by
      simpa [Fmap] using congrArg (fun q : F × F × F => q.2.1) heq
    have hx1eq : x1Of l = x1Of l' := by
      simpa [Fmap] using congrArg (fun q : F × F × F => q.2.2) heq
    have hp0inc : projIncident (affinePt (x0Of l) 0) l := by
      rw [← hp0Of_eq l hl]
      exact hp0Of_inc l hl
    have hp0inc' : projIncident (affinePt (x0Of l) 0) l' := by
      rw [hx0eq, ← hp0Of_eq l' hl']
      exact hp0Of_inc l' hl'
    have hp1inc : projIncident (affinePt (x1Of l) 1) l := by
      rw [← hp1Of_eq l hl]
      exact hp1Of_inc l hl
    have hp1inc' : projIncident (affinePt (x1Of l) 1) l' := by
      rw [hx1eq, ← hp1Of_eq l' hl']
      exact hp1Of_inc l' hl'
    have hll' : l = l' :=
      Impl.Incidence.ProjectiveGrid.nonhoriz_line_two_points_unique l l' (x0Of l) (x1Of l)
        hp0inc hp1inc hp0inc' hp1inc'
    have hreprp := hrepr_eq p hp
    have hreprp' := hrepr_eq p' hp'
    have hpinc : projIncident (affinePt (xOf p) (tOf p)) l := by
      rw [← hreprp]
      exact ha'.2.1
    have hpinc'_l : projIncident (affinePt (xOf p') (tOf p)) l := by
      rw [hll']
      rw [ht_eq, ← hreprp']
      exact hb'.2.1
    have hxeq : xOf p = xOf p' :=
      Impl.Incidence.ProjectiveGrid.nonhoriz_line_at_most_one_on_row l (xOf p) (xOf p') (tOf p)
        (hnonhoriz' l hl) hpinc hpinc'_l
    apply Prod.ext
    · calc
        p = affinePt (xOf p) (tOf p) := hreprp
        _ = affinePt (xOf p') (tOf p) := by rw [hxeq]
        _ = affinePt (xOf p') (tOf p') := by rw [ht_eq]
        _ = p' := hreprp'.symm
    · exact hll'
  have hTcard : T.card = Dom.card := by
    dsimp [T]
    exact Finset.card_image_of_injOn hF_inj
  have hTsubset : T ⊆ B' ×ˢ (A ×ˢ A) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨pl, hpl, rfl⟩
    rcases pl with ⟨p, l⟩
    have ha' := Finset.mem_filter.mp hpl
    have hp : p ∈ P0 := (Finset.mem_product.mp ha'.1).1
    have hl : l ∈ L' := (Finset.mem_product.mp ha'.1).2
    exact Finset.mem_product.mpr ⟨htOf_mem p hp,
      Finset.mem_product.mpr ⟨hx0Of_mem l hl, hx1Of_mem l hl⟩⟩
  have hTprop : ∀ q ∈ T,
      q.1 ≠ 0 ∧ q.1 ≠ 1 ∧ (1 - q.1) * q.2.1 + q.1 * q.2.2 ∈ A := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨pl, hpl, rfl⟩
    rcases pl with ⟨p, l⟩
    have ha' := Finset.mem_filter.mp hpl
    have hp : p ∈ P0 := (Finset.mem_product.mp ha'.1).1
    have hl : l ∈ L' := (Finset.mem_product.mp ha'.1).2
    have ht0 : tOf p ≠ 0 := ha'.2.2.1
    have ht1 : tOf p ≠ 1 := ha'.2.2.2
    have hreprp := hrepr_eq p hp
    have hcol : xOf p = (1 - tOf p) * x0Of l + tOf p * x1Of l := by
      apply Impl.Incidence.ProjectiveGrid.nonhoriz_line_collinear_formula l (x0Of l) (x1Of l)
        (xOf p) (tOf p)
      · exact hnonhoriz' l hl
      · rw [← hp0Of_eq l hl]
        exact hp0Of_inc l hl
      · rw [← hp1Of_eq l hl]
        exact hp1Of_inc l hl
      · rw [← hreprp]
        exact ha'.2.1
    refine ⟨ht0, ht1, ?_⟩
    rw [← hcol]
    exact hxOf_mem p hp

  refine ⟨B', T, hB'card, h0B', h1B', hTsubset, ?_, hTprop⟩
  rw [hTcard]
  norm_num
  exact hDom_lower

end
end Impl.CollinearTriples.TripleCount
