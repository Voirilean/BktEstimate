import BktEstimate.Impl.Incidence.IncidenceRegularization
import BktEstimate.Impl.Incidence.TwoBushExtraction

/-!
# Two-bushes assembly

Compose incidence regularization with the bush-counting lemmas.  The locked
two-bush extractor demands sixteen times `N^{3/2-ε}` incidences, while
regularization only retains a positive multiple of that power, so the extractor
is not applied as a black box.  Its public lemmas `bush_card_lower` and
`exists_common_neighbor_pair` run directly on the regularized configuration.
The resulting statement is the one fixed by card C06C.
-/

namespace Impl.Incidence.TwoBushesAssembly

open Classical Finset
open Specs.MainStatement
open Impl.Incidence.IncidenceRegularization
open Impl.Incidence.TwoBushExtraction

noncomputable local instance {P : Prop} : Decidable P := Classical.propDecidable P

lemma pointDeg_eq {F : Type*} [Field F]
    (L : Finset (ProjLine F)) (p : ProjPoint F) :
    pointDeg L p = (L.filter fun l => projIncident p l).card := by
  classical
  unfold pointDeg
  rfl

lemma lineDeg_eq {F : Type*} [Field F]
    (P : Finset (ProjPoint F)) (l : ProjLine F) :
    lineDeg P l = (P.filter fun p => projIncident p l).card := by
  classical
  unfold lineDeg
  rfl

lemma pointDeg_mono {F : Type*} [Field F]
    {L₁ L₂ : Finset (ProjLine F)} (h : L₁ ⊆ L₂) (p : ProjPoint F) :
    pointDeg L₁ p ≤ pointDeg L₂ p := by
  classical
  rw [pointDeg_eq, pointDeg_eq]
  exact card_le_card (filter_subset_filter (fun l => projIncident p l) h)

/-- Assembled two-bushes theorem: the same statement as
`two_bushes_from_high_incidences` on card C06C. -/
noncomputable def MainStatement : Prop :=
  ∃ (C₀ K₁ c₁ c_L c_P : ℝ),
    0 < C₀ ∧ 0 < K₁ ∧ 0 < c₁ ∧ 0 < c_L ∧ 0 < c_P ∧
    ∀ (ε : ℝ), 0 < ε → ε ≤ (1 : ℝ) / 24 →
      ∃ (N₀ : ℝ), 1 < N₀ ∧
        ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F]
          (N : ℝ) (P : Finset (ProjPoint F)) (L : Finset (ProjLine F)),
          N₀ ≤ N →
          (P.card : ℝ) ≤ N →
          (L.card : ℝ) ≤ N →
          C₀ * N ^ ((3 : ℝ) / 2 - ε) ≤ (projIncidences P L : ℝ) →
          ∃ (P' : Finset (ProjPoint F)) (L' : Finset (ProjLine F))
            (p₀ p₁ : ProjPoint F) (m_L M_L : ℕ),
            P' ⊆ P ∧ L' ⊆ L ∧ p₀ ∈ P' ∧ p₁ ∈ P' ∧ p₀ ≠ p₁ ∧
            2 ≤ m_L ∧
            c_L * N ^ ((1 : ℝ) / 2 - ε) ≤ (m_L : ℝ) ∧
            (M_L : ℝ) ≤ N ^ ((1 : ℝ) / 2 + ε) ∧
            (∀ l ∈ L', m_L ≤ (P'.filter fun p => projIncident p l).card) ∧
            (∀ l ∈ L', (P'.filter fun p => projIncident p l).card ≤ M_L) ∧
            (∀ p ∈ P', c_P * N ^ ((1 : ℝ) / 2 - ε) ≤
              ((L.filter fun l => projIncident p l).card : ℝ)) ∧
            c₁ * N ^ ((1 : ℝ) - K₁ * ε) ≤
              ((P'.filter fun p =>
                (p ≠ p₀ ∧ ∃ l ∈ L', projIncident p l ∧ projIncident p₀ l) ∧
                (p ≠ p₁ ∧ ∃ l ∈ L', projIncident p l ∧
                  projIncident p₁ l)).card : ℝ)

theorem main : MainStatement := by
  obtain ⟨C₀, cI, cL0, cP0, hC₀, hcI, hcL0, hcP0, hreg⟩ := regularization
  set c₁ : ℝ := (cP0 * cL0 / 4) ^ 2 / 2
  have hc₁ : 0 < c₁ := by
    dsimp [c₁]
    positivity
  have hcLhalf : 0 < cL0 / 2 := by positivity
  refine ⟨C₀, 6, c₁, cL0 / 2, cP0, hC₀, by norm_num, hc₁, hcLhalf, hcP0, ?_⟩
  intro ε hεpos hεle
  obtain ⟨Nreg, hNreg, hregN⟩ := hreg ε hεpos hεle
  set a : ℝ := (1 : ℝ) / 2 - ε
  have ha : 0 < a := by
    dsimp [a]
    linarith
  set T : ℝ := max (4 / cL0) (4 / cP0)
  have hTpos : 0 < T := by
    have h4 : 0 < (4 : ℝ) / cL0 := by positivity
    exact lt_of_lt_of_le h4 (le_max_left _ _)
  set N₀ : ℝ := max Nreg (T ^ (1 / a))
  have hN₀ : 1 < N₀ := lt_of_lt_of_le hNreg (le_max_left _ _)
  refine ⟨N₀, hN₀, ?_⟩
  intro F _ _ _ N P L hN hP _hL hI
  have hNgt : 1 < N := lt_of_lt_of_le hN₀ hN
  have hNpos : 0 < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := le_of_lt hNgt
  have hNa : T ≤ N ^ a := by
    by_cases hT1 : T ≤ 1
    · exact le_trans hT1 (Real.one_le_rpow hN1 (le_of_lt ha))
    · have hTgt : 1 < T := lt_of_not_ge hT1
      have hbase : T ^ (1 / a) ≤ N := le_trans (le_max_right _ _) hN
      have hid : (T ^ (1 / a)) ^ a = T := by
        calc
          (T ^ (1 / a)) ^ a = T ^ ((1 / a) * a) :=
            (Real.rpow_mul (le_of_lt hTpos) (1 / a) a).symm
          _ = T ^ (1 : ℝ) := by
            congr 1
            field_simp [ha.ne']
          _ = T := Real.rpow_one _
      have hmono : (T ^ (1 / a)) ^ a ≤ N ^ a :=
        Real.rpow_le_rpow (le_of_lt (Real.rpow_pos_of_pos hTpos _)) hbase (le_of_lt ha)
      exact hid ▸ hmono
  have h4L : (4 : ℝ) / cL0 ≤ T := le_max_left _ _
  have h4P : (4 : ℝ) / cP0 ≤ T := le_max_right _ _
  have hrL : (4 : ℝ) ≤ cL0 * N ^ a := by
    have hdiv : (4 : ℝ) / cL0 ≤ N ^ a := le_trans h4L hNa
    calc
      (4 : ℝ) = cL0 * (4 / cL0) := by field_simp
      _ ≤ cL0 * N ^ a := mul_le_mul_of_nonneg_left hdiv (le_of_lt hcL0)
  have hrP : (4 : ℝ) ≤ cP0 * N ^ a := by
    have hdiv : (4 : ℝ) / cP0 ≤ N ^ a := le_trans h4P hNa
    calc
      (4 : ℝ) = cP0 * (4 / cP0) := by field_simp
      _ ≤ cP0 * N ^ a := mul_le_mul_of_nonneg_left hdiv (le_of_lt hcP0)
  have hNreg_le : Nreg ≤ N := le_trans (le_max_left _ _) hN
  obtain ⟨P1, L1, M_L, hP1sub, hL1sub, hpdeg, hldeg, hMdeg, hMup, hI1⟩ :=
    hregN N P L hNreg_le hP _hL hI
  classical
  have hP1ne : P1.Nonempty := by
    by_contra hempty
    have hPempty : P1 = ∅ := not_nonempty_iff_eq_empty.mp hempty
    have hzero : projIncidences P1 L1 = 0 := by
      unfold projIncidences
      simp [hPempty]
    have hpow : 0 < cI * N ^ ((3 : ℝ) / 2 - ε) :=
      mul_pos hcI (Real.rpow_pos_of_pos hNpos _)
    have hIpos : 0 < (projIncidences P1 L1 : ℝ) := lt_of_lt_of_le hpow hI1
    have hcast : (projIncidences P1 L1 : ℝ) = 0 := by exact_mod_cast hzero
    exact absurd hcast hIpos.ne'
  have hlt := Nat.lt_floor_add_one (cL0 * N ^ a)
  set m : ℕ := Nat.floor (cL0 * N ^ a)
  have hm_gt : cL0 * N ^ a - 1 < (m : ℝ) := by linarith
  have hm_ge : cL0 * N ^ a - 1 ≤ (m : ℝ) := le_of_lt hm_gt
  have hm_half : (cL0 * N ^ a) / 4 ≤ (m : ℝ) - 1 := by
    linarith [hrL, hm_ge]
  have hm2 : (2 : ℕ) ≤ m := by
    have h2 : (2 : ℝ) ≤ (m : ℝ) := by linarith [hrL, hm_ge]
    exact_mod_cast h2
  have hm1 : (1 : ℕ) ≤ m := le_trans (by norm_num) hm2
  have hfloor_le : (m : ℝ) ≤ cL0 * N ^ a := Nat.floor_le (by positivity)
  have hline_m : ∀ l ∈ L1, m ≤ lineDeg P1 l := by
    intro l hl
    have hreal : (m : ℝ) ≤ (lineDeg P1 l : ℝ) := le_trans hfloor_le (hldeg l hl)
    exact_mod_cast hreal
  set coef : ℝ := cP0 * cL0 / 4
  set K : ℝ := coef * N ^ (1 - 2 * ε)
  have hK_eq : K = (cP0 * N ^ a) * ((cL0 * N ^ a) / 4) := by
    have hmul : N ^ a * N ^ a = N ^ (a + a) := (Real.rpow_add hNpos a a).symm
    have hadd : a + a = 1 - 2 * ε := by
      dsimp [a]
      ring
    dsimp [K, coef]
    calc
      (cP0 * cL0 / 4) * N ^ (1 - 2 * ε)
          = (cP0 * cL0 / 4) * N ^ (a + a) := by rw [← hadd]
      _ = (cP0 * cL0 / 4) * (N ^ a * N ^ a) := by rw [← hmul]
      _ = (cP0 * N ^ a) * ((cL0 * N ^ a) / 4) := by ring
  have hK2 : (2 : ℝ) ≤ K := by
    have hL4 : (1 : ℝ) ≤ (cL0 * N ^ a) / 4 := by linarith [hrL]
    have hmul : (4 : ℝ) * 1 ≤ (cP0 * N ^ a) * ((cL0 * N ^ a) / 4) :=
      mul_le_mul hrP hL4 (by norm_num) (by linarith [hrP])
    rw [hK_eq]
    linarith
  let Nbr : ProjPoint F → Finset (ProjPoint F) := fun p =>
    P1.filter fun q => q ≠ p ∧ ∃ l ∈ L1, projIncident p l ∧ projIncident q l
  have hNbr_sub : ∀ p, Nbr p ⊆ P1 := fun p => filter_subset _ _
  have hNbr_sym : ∀ {p q : ProjPoint F}, p ∈ P1 → q ∈ P1 → (q ∈ Nbr p ↔ p ∈ Nbr q) := by
    intro p q hp hq
    constructor
    · intro hqp
      have h' := mem_filter.mp hqp
      rcases h'.2.2 with ⟨l, hl, hpl, hql⟩
      exact mem_filter.mpr ⟨hp, Ne.symm h'.2.1, ⟨l, hl, hql, hpl⟩⟩
    · intro hpq
      have h' := mem_filter.mp hpq
      rcases h'.2.2 with ⟨l, hl, hql, hpl⟩
      exact mem_filter.mpr ⟨hq, Ne.symm h'.2.1, ⟨l, hl, hpl, hql⟩⟩
  have hK : ∀ p ∈ P1, K ≤ ((Nbr p).card : ℝ) := by
    intro p hp
    have hb := bush_card_lower P1 L1 m hline_m p hp
    have hdeg : cP0 * N ^ a ≤ (pointDeg L1 p : ℝ) := hpdeg p hp
    have hprod : K ≤ (pointDeg L1 p : ℝ) * ((m : ℝ) - 1) := by
      calc
        K = (cP0 * N ^ a) * ((cL0 * N ^ a) / 4) := hK_eq
        _ ≤ (pointDeg L1 p : ℝ) * ((cL0 * N ^ a) / 4) :=
          mul_le_mul_of_nonneg_right hdeg (by positivity)
        _ ≤ (pointDeg L1 p : ℝ) * ((m : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left hm_half (by positivity)
    have hbR : ((pointDeg L1 p * (m - 1) : ℕ) : ℝ) ≤ ((Nbr p).card : ℝ) := by
      dsimp [Nbr]
      exact_mod_cast hb
    have hcast : ((pointDeg L1 p * (m - 1) : ℕ) : ℝ) =
        (pointDeg L1 p : ℝ) * ((m : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hm1, Nat.cast_one]
    rw [hcast] at hbR
    exact le_trans hprod hbR
  rcases hP1ne with ⟨p₀, hp₀⟩
  obtain ⟨p₁, hp₁, hp₁ne, hpair⟩ :=
    exists_common_neighbor_pair P1 Nbr p₀ hp₀ hNbr_sub hNbr_sym K hK hK2
  have hhalf_m : (cL0 / 2) * N ^ a ≤ (m : ℝ) := by
    have hhalf : (cL0 * N ^ a) / 2 ≤ (m : ℝ) := by linarith [hrL, hm_ge]
    linarith
  have hpow_mono : N ^ (1 - 6 * ε) ≤ N ^ (1 - 4 * ε) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hratio : K ^ 2 / (2 * N) = c₁ * N ^ (1 - 4 * ε) := by
    have hpow2 : (N ^ (1 - 2 * ε)) ^ 2 = N ^ (2 - 4 * ε) := by
      rw [pow_two]
      calc
        (N ^ (1 - 2 * ε)) * (N ^ (1 - 2 * ε))
            = N ^ ((1 - 2 * ε) + (1 - 2 * ε)) := (Real.rpow_add hNpos _ _).symm
        _ = N ^ (2 - 4 * ε) := by
          congr 1
          ring
    have hsub : N ^ (2 - 4 * ε) / N = N ^ (1 - 4 * ε) := by
      have h := Real.rpow_sub hNpos (2 - 4 * ε) (1 : ℝ)
      rw [Real.rpow_one] at h
      calc
        N ^ (2 - 4 * ε) / N = N ^ (2 - 4 * ε - 1) := h.symm
        _ = N ^ (1 - 4 * ε) := by
          congr 1
          ring
    dsimp [K, c₁, coef]
    calc
      ((cP0 * cL0 / 4) * N ^ (1 - 2 * ε)) ^ 2 / (2 * N)
          = (cP0 * cL0 / 4) ^ 2 * (N ^ (1 - 2 * ε)) ^ 2 / (2 * N) := by ring
      _ = (cP0 * cL0 / 4) ^ 2 * N ^ (2 - 4 * ε) / (2 * N) := by rw [hpow2]
      _ = ((cP0 * cL0 / 4) ^ 2 / 2) * (N ^ (2 - 4 * ε) / N) := by ring
      _ = ((cP0 * cL0 / 4) ^ 2 / 2) * N ^ (1 - 4 * ε) := by rw [hsub]
  let G : Finset (ProjPoint F) :=
    P1.filter fun p =>
      (p ≠ p₀ ∧ ∃ l ∈ L1, projIncident p l ∧ projIncident p₀ l) ∧
      (p ≠ p₁ ∧ ∃ l ∈ L1, projIncident p l ∧ projIncident p₁ l)
  have hGsub : Nbr p₀ ∩ Nbr p₁ ⊆ G := by
    intro q hq
    have hq0 := (mem_inter.mp hq).1
    have hq1 := (mem_inter.mp hq).2
    have hq0' := mem_filter.mp hq0
    have hq1' := mem_filter.mp hq1
    rcases hq0'.2.2 with ⟨l₀, hl₀, hp₀l, hql₀⟩
    rcases hq1'.2.2 with ⟨l₁, hl₁, hp₁l, hql₁⟩
    exact mem_filter.mpr
      ⟨hq0'.1,
        ⟨⟨hq0'.2.1, ⟨l₀, hl₀, hql₀, hp₀l⟩⟩,
         ⟨hq1'.2.1, ⟨l₁, hl₁, hql₁, hp₁l⟩⟩⟩⟩
  have hinter : ((Nbr p₀ ∩ Nbr p₁).card : ℝ) ≤ (G.card : ℝ) := by
    exact_mod_cast card_le_card hGsub
  have hPcard : (P1.card : ℝ) ≤ N :=
    le_trans (Nat.cast_le.mpr (card_le_card hP1sub)) hP
  have hPcard_pos : (0 : ℝ) < (P1.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨p₀, hp₀⟩
  have hden : 2 * (P1.card : ℝ) ≤ 2 * N := by linarith
  have hdiv : K ^ 2 / (2 * N) ≤ K ^ 2 / (2 * (P1.card : ℝ)) :=
    div_le_div_of_nonneg_left (sq_nonneg K) (by positivity) hden
  have htotal : c₁ * N ^ (1 - 6 * ε) ≤ (G.card : ℝ) := by
    calc
      c₁ * N ^ (1 - 6 * ε) ≤ c₁ * N ^ (1 - 4 * ε) :=
        mul_le_mul_of_nonneg_left hpow_mono (le_of_lt hc₁)
      _ = K ^ 2 / (2 * N) := hratio.symm
      _ ≤ K ^ 2 / (2 * (P1.card : ℝ)) := hdiv
      _ ≤ ((Nbr p₀ ∩ Nbr p₁).card : ℝ) := hpair
      _ ≤ (G.card : ℝ) := hinter
  refine ⟨P1, L1, p₀, p₁, m, M_L, hP1sub, hL1sub, hp₀, hp₁, Ne.symm hp₁ne, hm2,
    ?_, hMup, ?_, ?_, ?_, ?_⟩
  · simpa [a] using hhalf_m
  · intro l hl
    rw [← lineDeg_eq]
    exact hline_m l hl
  · intro l hl
    rw [← lineDeg_eq]
    exact hMdeg l hl
  · intro p hp
    rw [← pointDeg_eq]
    exact le_trans (hpdeg p hp) (by exact_mod_cast pointDeg_mono hL1sub p)
  · simpa [G, a] using htotal

end Impl.Incidence.TwoBushesAssembly
