import BktEstimate.Impl.Incidence.HorizontalProductWitnesses
import BktEstimate.Impl.Incidence.TypedGridProductPaths
import BktEstimate.Specs.MainStatement
import Mathlib.Tactic

namespace Impl.Incidence.ExceptionalNonExpansive

open Finset
open Specs.MainStatement (prodset)
open Impl.Incidence.TypedGridProductPaths (goodGridProducts)

/-- Exceptional-products bound in the non-expansive case.

If some nonempty `A ⊆ U` violates `s·|A|² < |AA|·|U||V|`, the popular-columns
estimate of `C06A4M6A` produces a large `W ⊆ V` with `|WW|·|A|²` controlled by
`|AA|`.  Combining the violation with `|AA|·|U||V| ≤ s·|A|²` gives the cubic
bound, and removing good grid products only decreases the cardinality. -/
theorem nonexpansive_case :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧
      ∀ {α : Type} [CommGroup α] [DecidableEq α]
        (U V : Finset α) (G : Finset (α × α)) (K : ℝ),
        let S := G.image fun p => p.1 * p.2
        let missing := (U ×ˢ V).filter fun p => p.1 * p.2 ∉ S
        G ⊆ U ×ˢ V → U.Nonempty → V.Nonempty → 1 ≤ K →
        (G.card : ℝ) * K ≥ (U.card : ℝ) * (V.card : ℝ) →
        (∀ u ∈ U, (V.card : ℝ) ≤
          ((G.filter fun p => p.1 = u).card : ℝ) * (2 * K)) →
        (∀ v ∈ V, (U.card : ℝ) ≤
          ((G.filter fun p => p.2 = v).card : ℝ) * (2 * K)) →
        K ^ 4 * ((U.card : ℝ) ^ 2 * (V.card : ℝ)) < (S.card : ℝ) ^ 3 →
        K ^ 4 * (S.card : ℝ) ^ 3 < (U.card : ℝ) * (V.card : ℝ) ^ 3 →
        (∀ T ⊆ S, (T.card : ℝ) ^ 6 ≤
          (S.card : ℝ) ^ 3 * (U.card : ℝ) ^ 2 * (V.card : ℝ) →
          (2 * K) * ((G.filter fun p => p.1 * p.2 ∈ T).card : ℝ) <
            (U.card : ℝ) * (V.card : ℝ)) →
        (∀ A ⊆ U, A.Nonempty → (S.card : ℝ) * (A.card : ℝ) ^ 2 <
          ((prodset A A).card : ℝ) * ((U.card : ℝ) * (V.card : ℝ))) →
        (S.card : ℝ) ^ 2 < (missing.card : ℝ) * (V.card : ℝ) →
        ¬ (∀ A ⊆ U, A.Nonempty → (S.card : ℝ) * (A.card : ℝ) ^ 2 <
          ((prodset A A).card : ℝ) * ((U.card : ℝ) * (V.card : ℝ))) →
        ∃ W ⊆ V, W.Nonempty ∧
          (W.card : ℝ) ≥ c * K ^ (-C) * (V.card : ℝ) ∧
          (((prodset W W) \ goodGridProducts U V S V (C * K ^ C)).card : ℝ) *
              ((U.card : ℝ) * (V.card : ℝ)) ≤
            C * K ^ C * (S.card : ℝ) ^ 3 := by
  refine ⟨(1 / 4 : ℝ), (16 : ℝ), by norm_num, by norm_num, ?_⟩
  intro α _ _ U V G K S missing hGsub hUnon hVnon hK hGden hcol hrow
    hsmall1 hsmall2 hconc hP hmiss hnotP
  classical
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  let u : ℝ := U.card
  let v : ℝ := V.card
  let s : ℝ := S.card
  let uv : ℝ := u * v
  have hu : 0 < u := Nat.cast_pos.mpr hUnon.card_pos
  have hv : 0 < v := Nat.cast_pos.mpr hVnon.card_pos
  have huvpos : 0 < uv := mul_pos hu hv
  have hs : 0 ≤ s := by dsimp [s]; positivity

  -- Extract a nonempty A ⊆ U violating the expansion inequality.
  have hnotP' : ¬ (∀ A ⊆ U, A.Nonempty →
      s * (A.card : ℝ) ^ 2 < ((prodset A A).card : ℝ) * uv) := by
    simpa [s, u, v, uv] using hnotP
  have hAexists : ∃ A ⊆ U, A.Nonempty ∧
      ¬ (s * (A.card : ℝ) ^ 2 < ((prodset A A).card : ℝ) * uv) := by
    by_contra h
    apply hnotP'
    intro A hAsub hAne
    by_contra hbad
    exact h ⟨A, hAsub, hAne, hbad⟩
  obtain ⟨A, hAsub, hAne, hAviol⟩ := hAexists
  let a : ℝ := A.card
  have hapos : 0 < a := Nat.cast_pos.mpr hAne.card_pos
  have ha2pos : 0 < a ^ 2 := pow_pos hapos 2
  have hAAuv : ((prodset A A).card : ℝ) * uv ≤ s * a ^ 2 := by
    exact le_of_not_gt (by simpa [a] using hAviol)

  -- The degree hypothesis on G implies the column-popularity hypothesis
  -- required by C06A4M6A: projection onto the second coordinate embeds
  -- the fiber of G over a into the columns of V with a·w ∈ S.
  have hcolumns : ∀ x ∈ A,
      v ≤ ((V.filter fun w => x * w ∈ S).card : ℝ) * (2 * K) := by
    intro x hxA
    have hxU : x ∈ U := hAsub hxA
    let Fx : Finset (α × α) := G.filter fun p => p.1 = x
    let Hx : Finset α := V.filter fun w => x * w ∈ S
    have hcard : Fx.card ≤ Hx.card := by
      apply card_le_card_of_injOn (fun p : α × α => p.2)
      · intro p hp
        dsimp [Fx] at hp
        rw [mem_filter] at hp
        dsimp [Hx]
        rw [mem_filter]
        constructor
        · exact (mem_product.mp (hGsub hp.1)).2
        · have hpS : p.1 * p.2 ∈ S := by
            dsimp [S]
            exact mem_image.mpr ⟨p, hp.1, rfl⟩
          simpa [hp.2] using hpS
      · intro p hp q hq heq
        have hp1 : p.1 = x := by
          have hp' : p ∈ G.filter (fun r => r.1 = x) := by simpa [Fx] using hp
          exact (mem_filter.mp hp').2
        have hq1 : q.1 = x := by
          have hq' : q ∈ G.filter (fun r => r.1 = x) := by simpa [Fx] using hq
          exact (mem_filter.mp hq').2
        exact Prod.ext (hp1.trans hq1.symm) (by simpa using heq)
    have hcardR : (Fx.card : ℝ) ≤ (Hx.card : ℝ) := by
      exact_mod_cast hcard
    have hcol_x : v ≤ (Fx.card : ℝ) * (2 * K) := by
      simpa [v, Fx] using hcol x hxU
    exact hcol_x.trans (mul_le_mul_of_nonneg_right hcardR (by positivity))

  obtain ⟨W, hWsub, hWne, hWcard, hWW⟩ :=
    Impl.Incidence.HorizontalProductWitnesses.popular_columns_product_bound
      A V S K hAne hVnon hK hcolumns

  have hWW' : ((prodset W W).card : ℝ) * a ^ 2 ≤
      16 * K ^ 2 * s ^ 2 * ((prodset A A).card : ℝ) := by
    simpa [s, a] using hWW
  have hstep1 : (((prodset W W).card : ℝ) * a ^ 2) * uv ≤
      (16 * K ^ 2 * s ^ 2 * ((prodset A A).card : ℝ)) * uv :=
    mul_le_mul_of_nonneg_right hWW' huvpos.le
  have hstep2 : 16 * K ^ 2 * s ^ 2 * (((prodset A A).card : ℝ) * uv) ≤
      16 * K ^ 2 * s ^ 2 * (s * a ^ 2) := by
    exact mul_le_mul_of_nonneg_left hAAuv (by positivity)
  have hstep2' : (16 * K ^ 2 * s ^ 2 * ((prodset A A).card : ℝ)) * uv ≤
      16 * K ^ 2 * s ^ 3 * a ^ 2 := by
    calc
      (16 * K ^ 2 * s ^ 2 * ((prodset A A).card : ℝ)) * uv =
          16 * K ^ 2 * s ^ 2 * (((prodset A A).card : ℝ) * uv) := by ring
      _ ≤ 16 * K ^ 2 * s ^ 2 * (s * a ^ 2) := hstep2
      _ = 16 * K ^ 2 * s ^ 3 * a ^ 2 := by ring
  have hWWuv : ((prodset W W).card : ℝ) * uv ≤ 16 * K ^ 2 * s ^ 3 := by
    apply (mul_le_mul_right ha2pos).mp
    calc
      (((prodset W W).card : ℝ) * uv) * a ^ 2 =
          (((prodset W W).card : ℝ) * a ^ 2) * uv := by ring
      _ ≤ (16 * K ^ 2 * s ^ 2 * ((prodset A A).card : ℝ)) * uv := hstep1
      _ ≤ 16 * K ^ 2 * s ^ 3 * a ^ 2 := hstep2'

  -- Size of W: v/(4K) ≤ |W|, and K^-16 ≤ K^-1 for K ≥ 1.
  have hWlower0 : v / (4 * K) ≤ (W.card : ℝ) := by
    rw [div_le_iff₀ (by positivity : 0 < 4 * K)]
    simpa [v, mul_comm] using hWcard
  have hpow_le : K ^ (-16 : ℝ) ≤ K ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hK (by norm_num)
  have hsize : (1 / 4 : ℝ) * K ^ (-16 : ℝ) * v ≤ (W.card : ℝ) := by
    calc
      (1 / 4 : ℝ) * K ^ (-16 : ℝ) * v ≤
          (1 / 4 : ℝ) * K ^ (-1 : ℝ) * v := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) hv.le
      _ = v / (4 * K) := by
        rw [Real.rpow_neg hKpos.le, Real.rpow_one]
        field_simp [hKpos.ne']
      _ ≤ (W.card : ℝ) := hWlower0

  -- Removing good grid products only decreases cardinality.
  let Ggood : Finset α := goodGridProducts U V S V ((16 : ℝ) * K ^ (16 : ℝ))
  have hdiffNat : ((prodset W W) \ Ggood).card ≤ (prodset W W).card :=
    card_le_card sdiff_subset
  have hdiffReal : (((prodset W W) \ Ggood).card : ℝ) ≤
      ((prodset W W).card : ℝ) := by
    exact_mod_cast hdiffNat
  have hdiffuv : (((prodset W W) \ Ggood).card : ℝ) * uv ≤
      ((prodset W W).card : ℝ) * uv :=
    mul_le_mul_of_nonneg_right hdiffReal huvpos.le

  -- 16 K² ≤ 16 K^16 = C·K^C for K ≥ 1.
  have hKpow216 : K ^ 2 ≤ K ^ (16 : ℝ) := by
    have h : K ^ (2 : ℝ) ≤ K ^ (16 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hK (by norm_num)
    simpa using h
  have hcoef : 16 * K ^ 2 * s ^ 3 ≤ (16 : ℝ) * K ^ (16 : ℝ) * s ^ 3 := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hKpow216 (by norm_num)) (by positivity)

  refine ⟨W, hWsub, hWne, ?_, ?_⟩
  · simpa [v] using hsize
  · simpa [Ggood, s, uv] using hdiffuv.trans (hWWuv.trans hcoef)

end Impl.Incidence.ExceptionalNonExpansive
