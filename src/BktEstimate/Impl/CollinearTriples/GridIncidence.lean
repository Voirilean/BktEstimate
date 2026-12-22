import BktEstimate.Specs.MainStatement
import BktEstimate.Impl.Combinatorics.SumsetFoundations
import BktEstimate.Impl.Incidence.ProjectiveGrid
import BktEstimate.Impl.Incidence.PopularityTwoBushes

/-!
# Two-bush grid and incidence lower bound in the normalized chart

This module packages the grid step of the Bourgain--Katz--Tao incidence
argument (Section 6, equations (11)--(14) of the paper).  Starting from a
configuration `P, L` in the projective chart with `|P|, |L| ≤ N` and at least
`C N^{3/2-ε}` incidences, card `C06C` supplies two bushes: points `p₀, p₁`,
a bush set `G` of common neighbours of size `Ω(N^{1-K₁ε})`, and a line family
`L'` in which every line has degree between `m_L = Ω(N^{1/2-ε})` and
`M_L = O(N^{1/2+ε})`.  Card `C06B` then normalizes the chart by an incidence
preserving pair of equivalences `φ, ψ` sending `p₀, p₁` to `[1:0:0]`, `[0:1:0]`
and produces the grid `A × B` together with the bound
`|G| ≤ M_L + |P₀|`, where `P₀ = P' ∩ (A × B)` in the `φ` chart.

Choosing `N` large compared with `c₁` and `c_P` makes `M_L ≤ |G|/2`, so the
grid `P₀` still has size `Ω(N^{1-Kε})`.  Every point of `P₀` retains degree
`Ω(N^{1/2-ε})` in `L`, and after applying `ψ` at most one horizontal line
(one through `[1:0:0]`) meets any given affine grid point, so the
non-horizontal incidence count between `φ(P₀)` and `ψ(L)` is
`Ω(N^{3/2-Kε})`.

The proposition `Statement` below records exactly this conclusion; the proof
only combines `Impl.Incidence.PopularityTwoBushes.two_bushes_from_high_incidences` and
`Impl.Incidence.ProjectiveGrid.proj_grid_from_two_bushes` with elementary real-power arithmetic.
-/

set_option maxHeartbeats 800000

namespace Impl.CollinearTriples.GridIncidence

open Classical
open Specs.MainStatement
open Impl.Incidence.ProjectiveGrid (affinePt projPt100)

noncomputable section

/-- The two-bush grid incidence statement: high incidences in `PF³` force a
grid `A × B` whose normalized slice `P₀` is large and still generates many
non-horizontal incidences.  The constant `K` controls the loss in the exponent
and the extra hypothesis `ε ≤ 1/(2K)` guarantees that all exponents stay
positive. -/
def Statement : Prop :=
  ∃ (C K c_g c_i : ℝ), 0 < C ∧ 0 < K ∧ 0 < c_g ∧ 0 < c_i ∧
    ∀ (ε : ℝ), 0 < ε → ε ≤ (1 : ℝ) / 24 → ε ≤ (1 : ℝ) / (2 * K) →
      ∃ (N₀ : ℝ), 1 < N₀ ∧
        ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F]
          (N : ℝ) (P : Finset (ProjPoint F)) (L : Finset (ProjLine F)),
          N₀ ≤ N →
          (P.card : ℝ) ≤ N →
          (L.card : ℝ) ≤ N →
          C * N ^ ((3 : ℝ) / 2 - ε) ≤ (projIncidences P L : ℝ) →
          ∃ (P' : Finset (ProjPoint F)) (L' : Finset (ProjLine F))
            (p₀ p₁ : ProjPoint F) (m_L M_L : ℕ)
            (φ : ProjPoint F ≃ ProjPoint F) (ψ : ProjLine F ≃ ProjLine F)
            (A B : Finset F) (P0 : Finset (ProjPoint F)),
            P' ⊆ P ∧ L' ⊆ L ∧ p₀ ∈ P' ∧ p₁ ∈ P' ∧ p₀ ≠ p₁ ∧
            2 ≤ m_L ∧
            (m_L - 1) * A.card ≤ P'.card ∧
            (m_L - 1) * B.card ≤ P'.card ∧
            P0 ⊆ P' ∧
            (∀ p ∈ P0, ∃ a ∈ A, ∃ b ∈ B,
              φ p = affinePt a b) ∧
            (P0.card : ℝ) ≥ c_g * N ^ (1 - K * ε) ∧
            (projIncidences (P0.image φ)
                ((L.image ψ).filter fun l =>
                  ¬ projIncident (projPt100 F) l) : ℝ)
              ≥ c_i * N ^ ((3 : ℝ) / 2 - K * ε)

/-- Proof of the grid incidence statement from the two-bushes theorem and
the projective-grid normalization. -/
theorem grid_incidence : Statement := by
  classical
  obtain ⟨C₀, K₁, c₁, c_L, c_P, hC₀, hK₁, hc₁, hcL, hcP, htwo⟩ :=
    Impl.Incidence.PopularityTwoBushes.two_bushes_from_high_incidences
  let K : ℝ := K₁ + 4
  have hKpos : 0 < K := by dsimp [K]; linarith
  have hKne : K ≠ 0 := ne_of_gt hKpos
  have hKgt3 : 3 < K := by dsimp [K]; linarith
  let c_g : ℝ := c₁ / 2
  have hcgpos : 0 < c_g := by dsimp [c_g]; positivity
  let c_i : ℝ := c₁ * c_P / 4
  have hcipos : 0 < c_i := by dsimp [c_i]; positivity
  refine ⟨C₀, K, c_g, c_i, hC₀, hKpos, hcgpos, hcipos, ?_⟩
  intro ε hεpos hεle24 hεleK
  obtain ⟨Nbase, hNbase, htwoN⟩ := htwo ε hεpos hεle24
  have hεK' : K * ε ≤ (1 : ℝ) / 2 := by
    calc
      K * ε ≤ K * ((1 : ℝ) / (2 * K)) := mul_le_mul_of_nonneg_left hεleK (le_of_lt hKpos)
      _ = (1 : ℝ) / 2 := by
        field_simp [hKne]
        ring
  have hεleK_inv : ε ≤ (2 * K)⁻¹ := by simpa [one_div] using hεleK
  have hK1p2 : K₁ + 2 = K - 2 := by dsimp [K]; ring
  have hKm2nonneg : 0 ≤ K - 2 := by linarith
  have hgap : (K₁ + 2) * ε - (1 : ℝ) / 2 ≤ -(1 / K) := by
    have hle : (K - 2) * ε ≤ (K - 2) / (2 * K) :=
      mul_le_mul_of_nonneg_left hεleK_inv hKm2nonneg
    rw [hK1p2]
    have hfrac : (K - 2) / (2 * K) - (1 : ℝ) / 2 = -(1 / K) := by
      field_simp [hKne]
      ring
    linarith
  let e : ℝ := (1 : ℝ) / K
  have hepos : 0 < e := by dsimp [e]; positivity
  let a : ℝ := (1 : ℝ) / 2 - ε
  have hapos : 0 < a := by dsimp [a]; linarith
  have hane : a ≠ 0 := ne_of_gt hapos
  let T₁ : ℝ := max 2 (2 / c₁)
  have hT₁ge2 : 2 ≤ T₁ := le_max_left _ _
  have hT₁ge : 2 / c₁ ≤ T₁ := le_max_right _ _
  have hT₁pos : 0 < T₁ := lt_of_lt_of_le (by norm_num) hT₁ge2
  let T₂ : ℝ := max 2 (2 / c_P)
  have hT₂ge2 : 2 ≤ T₂ := le_max_left _ _
  have hT₂ge : 2 / c_P ≤ T₂ := le_max_right _ _
  have hT₂pos : 0 < T₂ := lt_of_lt_of_le (by norm_num) hT₂ge2
  let N₀ : ℝ := max Nbase (max (T₁ ^ K) (T₂ ^ (1 / a)))
  have hN₀gt1 : 1 < N₀ := lt_of_lt_of_le hNbase (le_max_left _ _)
  refine ⟨N₀, hN₀gt1, ?_⟩
  intro F _ _ _ N P L hN hP hL hI
  have hNgt1 : 1 < N := lt_of_lt_of_le hN₀gt1 hN
  have hNpos : 0 < N := by linarith
  have hNge1 : (1 : ℝ) ≤ N := le_of_lt hNgt1
  have hNbase_le : Nbase ≤ N := le_trans (le_max_left _ _) hN
  -- Extract the two bushes.
  obtain ⟨P', L', p₀, p₁, m_L, M_L, hP'sub, hL'sub, hp₀, hp₁, hp₀p₁, hm2,
      hmLower, hMLupper, hlineLower, hlineUpper, hpointDeg, hGlower0⟩ :=
    htwoN N P L hNbase_le hP hL hI
  let hG_def : Finset (ProjPoint F) :=
    P'.filter fun p =>
      (p ≠ p₀ ∧ ∃ l ∈ L', projIncident p l ∧ projIncident p₀ l) ∧
      (p ≠ p₁ ∧ ∃ l ∈ L', projIncident p l ∧ projIncident p₁ l)
  have hGlower0' : c₁ * N ^ ((1 : ℝ) - K₁ * ε) ≤ (hG_def.card : ℝ) := by
    simpa [hG_def] using hGlower0
  -- Normalize the chart using the two-bush grid theorem.
  obtain ⟨φ, ψ, A, B, hinc, hφp0, hφp1, hA, hB, hGupper0⟩ :=
    Impl.Incidence.ProjectiveGrid.proj_grid_from_two_bushes
      P' L' p₀ p₁ m_L M_L hp₀p₁ hlineLower hlineUpper
  let P0 : Finset (ProjPoint F) := P'.filter fun p =>
    ∃ a ∈ A, ∃ b ∈ B, φ p = affinePt a b
  have hP0sub : P0 ⊆ P' := by
    intro p hp
    exact (Finset.mem_filter.mp hp).1
  have hP0grid : ∀ p ∈ P0, ∃ a ∈ A, ∃ b ∈ B,
      φ p = affinePt a b := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  have hGupper : hG_def.card ≤ M_L + P0.card := by
    simpa [hG_def, P0] using hGupper0
  -- N^{1/K} ≥ 2 / c₁.
  have hT₁K_le_N : T₁ ^ K ≤ N := by
    exact le_trans (le_trans (le_max_left (T₁ ^ K) (T₂ ^ (1 / a)))
      (le_max_right Nbase (max (T₁ ^ K) (T₂ ^ (1 / a))))) hN
  have hroot₁ : 2 / c₁ ≤ N ^ e := by
    have hpow : (T₁ ^ K) ^ e ≤ N ^ e :=
      Real.rpow_le_rpow (by positivity) hT₁K_le_N (le_of_lt hepos)
    have hid : (T₁ ^ K) ^ e = T₁ := by
      calc
        (T₁ ^ K) ^ e = T₁ ^ (K * e) := (Real.rpow_mul (le_of_lt hT₁pos) K e).symm
        _ = T₁ ^ (1 : ℝ) := by
          congr 1
          dsimp [e]
          field_simp [hKne]
        _ = T₁ := Real.rpow_one _
    rw [hid] at hpow
    exact le_trans hT₁ge hpow
  -- N^{a} ≥ 2 / c_P.
  have hT₂a_le_N : T₂ ^ (1 / a) ≤ N := by
    exact le_trans (le_trans (le_max_right (T₁ ^ K) (T₂ ^ (1 / a)))
      (le_max_right Nbase (max (T₁ ^ K) (T₂ ^ (1 / a))))) hN
  have hroot₂ : 2 / c_P ≤ N ^ a := by
    have hpow : (T₂ ^ (1 / a)) ^ a ≤ N ^ a :=
      Real.rpow_le_rpow (by positivity) hT₂a_le_N (le_of_lt hapos)
    have hid : (T₂ ^ (1 / a)) ^ a = T₂ := by
      calc
        (T₂ ^ (1 / a)) ^ a = T₂ ^ ((1 / a) * a) :=
          (Real.rpow_mul (le_of_lt hT₂pos) (1 / a) a).symm
        _ = T₂ ^ (1 : ℝ) := by
          congr 1
          field_simp [hane]
        _ = T₂ := Real.rpow_one _
    rw [hid] at hpow
    exact le_trans hT₂ge hpow
  have hdeg2 : (2 : ℝ) ≤ c_P * N ^ a := by
    have hmul := mul_le_mul_of_nonneg_left hroot₂ (le_of_lt hcP)
    have hcalc : c_P * (2 / c_P) = 2 := by field_simp [hcP.ne']
    linarith
  -- The ratio N^{(K₁+2)ε-1/2} ≤ c₁/2.
  have hgapN : N ^ ((K₁ + 2) * ε - (1 : ℝ) / 2) ≤ N ^ (-(1 / K)) :=
    Real.rpow_le_rpow_of_exponent_le hNge1 hgap
  have hnegpow : N ^ (-(1 / K)) ≤ c₁ / 2 := by
    rw [show -(1 / K) = -e by rfl, Real.rpow_neg (le_of_lt hNpos)]
    have hrecip : (N ^ e)⁻¹ ≤ (2 / c₁)⁻¹ :=
      inv_le_inv_of_le (by positivity) hroot₁
    have hinv : (2 / c₁)⁻¹ = c₁ / 2 := by field_simp [hc₁.ne']
    simpa [hinv] using hrecip
  -- M_L ≤ (c₁/2) N^{1-(K₁+1)ε}.
  have hM_bound : (M_L : ℝ) ≤ (c₁ / 2) * N ^ ((1 : ℝ) - (K₁ + 1) * ε) := by
    have h1 : (M_L : ℝ) ≤ N ^ ((1 : ℝ) / 2 + ε) := hMLupper
    have h2 : N ^ ((1 : ℝ) / 2 + ε) ≤ (c₁ / 2) * N ^ ((1 : ℝ) - (K₁ + 1) * ε) := by
      calc
        N ^ ((1 : ℝ) / 2 + ε) =
            N ^ ((1 : ℝ) - (K₁ + 1) * ε) * N ^ ((K₁ + 2) * ε - (1 : ℝ) / 2) := by
          rw [← Real.rpow_add hNpos]
          congr 1
          ring
        _ ≤ N ^ ((1 : ℝ) - (K₁ + 1) * ε) * (c₁ / 2) :=
          mul_le_mul_of_nonneg_left (le_trans hgapN hnegpow)
            (le_of_lt (Real.rpow_pos_of_pos hNpos _))
        _ = (c₁ / 2) * N ^ ((1 : ℝ) - (K₁ + 1) * ε) := by ring
    exact le_trans h1 h2
  -- |G| ≥ c₁ N^{1-(K₁+1)ε}.
  have hG_bound : c₁ * N ^ ((1 : ℝ) - (K₁ + 1) * ε) ≤ (hG_def.card : ℝ) := by
    have hexp : (1 : ℝ) - (K₁ + 1) * ε ≤ (1 : ℝ) - K₁ * ε := by linarith [hεpos]
    have hmono : N ^ ((1 : ℝ) - (K₁ + 1) * ε) ≤ N ^ ((1 : ℝ) - K₁ * ε) :=
      Real.rpow_le_rpow_of_exponent_le hNge1 hexp
    exact le_trans (mul_le_mul_of_nonneg_left hmono (le_of_lt hc₁)) hGlower0'
  -- M_L ≤ |G|/2, hence |P₀| ≥ |G|/2.
  have hGupperR : (hG_def.card : ℝ) ≤ (M_L : ℝ) + (P0.card : ℝ) := by
    exact_mod_cast hGupper
  have hMhalf : (M_L : ℝ) ≤ (hG_def.card : ℝ) / 2 := by
    linarith [hM_bound, hG_bound]
  have hP0half : (hG_def.card : ℝ) / 2 ≤ (P0.card : ℝ) := by
    linarith [hGupperR, hMhalf]
  have hP0_sharp : (c₁ / 2) * N ^ ((1 : ℝ) - (K₁ + 1) * ε) ≤ (P0.card : ℝ) := by
    have hhalf : (c₁ / 2) * N ^ ((1 : ℝ) - (K₁ + 1) * ε) ≤ (hG_def.card : ℝ) / 2 := by
      linarith [hG_bound]
    exact le_trans hhalf hP0half
  have hP0_final : c_g * N ^ (1 - K * ε) ≤ (P0.card : ℝ) := by
    have hexp : 1 - K * ε ≤ (1 : ℝ) - (K₁ + 1) * ε := by
      dsimp [K]
      linarith
    have hmono : N ^ (1 - K * ε) ≤ N ^ ((1 : ℝ) - (K₁ + 1) * ε) :=
      Real.rpow_le_rpow_of_exponent_le hNge1 hexp
    dsimp [c_g]
    exact le_trans (mul_le_mul_of_nonneg_left hmono (by positivity)) hP0_sharp
  -- Number incidences between the normalized grid slice and ψ(L) minus the
  -- horizontal lines through [1:0:0].
  let Limg : Finset (ProjLine F) := L.image ψ
  let Limg' : Finset (ProjLine F) :=
    Limg.filter fun l => ¬ projIncident (projPt100 F) l
  let Pimg : Finset (ProjPoint F) := P0.image φ
  have hcount : ∀ (Q : Finset (ProjPoint F)) (T : Finset (ProjLine F)),
      projIncidences Q T = ∑ q in Q, (T.filter fun l => projIncident q l).card := by
    intro Q T
    unfold projIncidences
    calc
      ((Q ×ˢ T).filter fun pl => projIncident pl.1 pl.2).card =
          ∑ x in (Q ×ˢ T).filter (fun pl => projIncident pl.1 pl.2), (1 : ℕ) := by
        rw [Finset.card_eq_sum_ones]
      _ = ∑ x in Q ×ˢ T, if projIncident x.1 x.2 then (1 : ℕ) else 0 := by
        rw [Finset.sum_filter]
      _ = ∑ q in Q, ∑ l in T, if projIncident q l then (1 : ℕ) else 0 := by
        rw [Finset.sum_product]
      _ = ∑ q in Q, (T.filter fun l => projIncident q l).card := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hψdeg (p : ProjPoint F) :
      (Limg.filter fun l => projIncident (φ p) l).card =
        (L.filter fun l => projIncident p l).card := by
    have hset : (L.filter fun l => projIncident p l).image ψ =
        Limg.filter fun l => projIncident (φ p) l := by
      ext l
      constructor
      · intro hl
        rcases Finset.mem_image.mp hl with ⟨l₀, hl₀, rfl⟩
        have hl₀' := Finset.mem_filter.mp hl₀
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨l₀, hl₀'.1, rfl⟩,
            (hinc p l₀).mpr hl₀'.2⟩
      · intro hl
        have hl' := Finset.mem_filter.mp hl
        rcases Finset.mem_image.mp hl'.1 with ⟨l₀, hl₀, rfl⟩
        exact Finset.mem_image.mpr
          ⟨l₀, Finset.mem_filter.mpr ⟨hl₀, (hinc p l₀).mp hl'.2⟩, rfl⟩
    rw [← hset]
    exact Finset.card_image_of_injective _ ψ.injective
  have hhoriz (p : ProjPoint F) (hp : p ∈ P0) :
      (Limg.filter fun l =>
        projIncident (projPt100 F) l ∧ projIncident (φ p) l).card ≤ 1 := by
    rcases hP0grid p hp with ⟨x, hx, y, hy, hφp⟩
    rw [Finset.card_le_one]
    intro l₁ hl₁ l₂ hl₂
    have hl₁' := Finset.mem_filter.mp hl₁
    have hl₂' := Finset.mem_filter.mp hl₂
    exact Impl.Incidence.ProjectiveGrid.affinePt_at_most_one_horiz_line l₁ l₂ x y
      hl₁'.2.1 hl₂'.2.1
      (by simpa [hφp] using hl₁'.2.2) (by simpa [hφp] using hl₂'.2.2)
  have hfiber (p : ProjPoint F) (hp : p ∈ P0) :
      c_P * N ^ ((1 : ℝ) / 2 - ε) - 1 ≤
        ((Limg'.filter fun l => projIncident (φ p) l).card : ℝ) := by
    have hdeg := hpointDeg p (hP0sub hp)
    have hψp := hψdeg p
    have hh := hhoriz p hp
    have hsub : (Limg.filter fun l => projIncident (φ p) l) ⊆
        (Limg'.filter fun l => projIncident (φ p) l) ∪
        (Limg.filter fun l =>
          projIncident (projPt100 F) l ∧ projIncident (φ p) l) := by
      intro l hl
      have hl' := Finset.mem_filter.mp hl
      by_cases hhor : projIncident (projPt100 F) l
      · exact Finset.mem_union.mpr (Or.inr
          (Finset.mem_filter.mpr ⟨hl'.1, hhor, hl'.2⟩))
      · exact Finset.mem_union.mpr (Or.inl
          (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨hl'.1, hhor⟩, hl'.2⟩))
    have hcardle : (Limg.filter fun l => projIncident (φ p) l).card ≤
        (Limg'.filter fun l => projIncident (φ p) l).card +
        (Limg.filter fun l =>
          projIncident (projPt100 F) l ∧ projIncident (φ p) l).card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hcardleR : ((Limg.filter fun l => projIncident (φ p) l).card : ℝ) ≤
        ((Limg'.filter fun l => projIncident (φ p) l).card : ℝ) + 1 := by
      have hc1 : ((Limg.filter fun l => projIncident (φ p) l).card : ℝ) ≤
          ((Limg'.filter fun l => projIncident (φ p) l).card : ℝ) +
          ((Limg.filter fun l =>
            projIncident (projPt100 F) l ∧ projIncident (φ p) l).card : ℝ) := by
        exact_mod_cast hcardle
      have hc2 : ((Limg.filter fun l =>
          projIncident (projPt100 F) l ∧ projIncident (φ p) l).card : ℝ) ≤ 1 := by
        exact_mod_cast hh
      linarith
    have hfullR : ((Limg.filter fun l => projIncident (φ p) l).card : ℝ) =
        ((L.filter fun l => projIncident p l).card : ℝ) := by
      exact_mod_cast hψp
    linarith
  have hsum_image :
      (∑ q in Pimg, (Limg'.filter fun l => projIncident q l).card) =
        ∑ p in P0, (Limg'.filter fun l => projIncident (φ p) l).card := by
    dsimp [Pimg]
    rw [Finset.sum_image]
    intro x hx y hy hxy
    exact φ.injective hxy
  have hincR : (P0.card : ℝ) * (c_P * N ^ ((1 : ℝ) / 2 - ε) - 1) ≤
      (projIncidences Pimg Limg' : ℝ) := by
    calc
      (P0.card : ℝ) * (c_P * N ^ ((1 : ℝ) / 2 - ε) - 1) =
          ∑ p in P0, (c_P * N ^ ((1 : ℝ) / 2 - ε) - 1) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_sub]
      _ ≤ ∑ p in P0, ((Limg'.filter fun l => projIncident (φ p) l).card : ℝ) := by
        exact Finset.sum_le_sum (fun p hp => hfiber p hp)
      _ = ((∑ p in P0, (Limg'.filter fun l => projIncident (φ p) l).card : ℕ) : ℝ) := by
        simp
      _ = ((∑ q in Pimg, (Limg'.filter fun l => projIncident q l).card : ℕ) : ℝ) := by
        rw [hsum_image]
      _ = (projIncidences Pimg Limg' : ℝ) := by
        rw [hcount Pimg Limg']
  have hinc_final : c_i * N ^ ((3 : ℝ) / 2 - K * ε) ≤
      (projIncidences Pimg Limg' : ℝ) := by
    have hhalfdeg : c_P * N ^ ((1 : ℝ) / 2 - ε) / 2 ≤
        c_P * N ^ ((1 : ℝ) / 2 - ε) - 1 := by
      linarith [hdeg2]
    have hpowprod : N ^ ((1 : ℝ) - (K₁ + 1) * ε) * N ^ ((1 : ℝ) / 2 - ε) =
        N ^ ((3 : ℝ) / 2 - (K₁ + 2) * ε) := by
      rw [← Real.rpow_add hNpos]
      congr 1
      ring
    have hKrel : K₁ + 2 = K - 2 := by dsimp [K]; ring
    have hexpK : (3 : ℝ) / 2 - K * ε ≤ (3 : ℝ) / 2 - (K₁ + 2) * ε := by
      rw [hKrel]
      linarith
    have hmonoK : N ^ ((3 : ℝ) / 2 - K * ε) ≤
        N ^ ((3 : ℝ) / 2 - (K₁ + 2) * ε) :=
      Real.rpow_le_rpow_of_exponent_le hNge1 hexpK
    have hci_eq : c_i = (c₁ / 2) * (c_P / 2) := by
      dsimp [c_i]
      ring
    calc
      c_i * N ^ ((3 : ℝ) / 2 - K * ε) ≤
          c_i * N ^ ((3 : ℝ) / 2 - (K₁ + 2) * ε) :=
        mul_le_mul_of_nonneg_left hmonoK (le_of_lt hcipos)
      _ = ((c₁ / 2) * N ^ ((1 : ℝ) - (K₁ + 1) * ε)) *
            (c_P * N ^ ((1 : ℝ) / 2 - ε) / 2) := by
        rw [hci_eq, ← hpowprod]
        ring
      _ ≤ (P0.card : ℝ) * (c_P * N ^ ((1 : ℝ) / 2 - ε) / 2) :=
        mul_le_mul_of_nonneg_right hP0_sharp (by positivity)
      _ ≤ (P0.card : ℝ) * (c_P * N ^ ((1 : ℝ) / 2 - ε) - 1) :=
        mul_le_mul_of_nonneg_left hhalfdeg (by positivity)
      _ ≤ (projIncidences Pimg Limg' : ℝ) := hincR
  refine ⟨P', L', p₀, p₁, m_L, M_L, φ, ψ, A, B, P0,
    hP'sub, hL'sub, hp₀, hp₁, hp₀p₁, hm2, hA, hB,
    hP0sub, hP0grid, hP0_final, ?_⟩
  simpa only [Pimg, Limg', Limg] using hinc_final

end
