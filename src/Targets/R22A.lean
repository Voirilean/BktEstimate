import BktEstimate.Specs.ResidualProductCounting
import Targets.C06A4M6C
import BktEstimate.Impl.Incidence.ResidualProducts.AmbientTripleFibers

namespace Targets.R22A

open Specs.MainStatement (prodset)
open Specs.ResidualProductCounting

theorem card_large_triple_fibers :
    ∀ {α : Type} [CommGroup α] [DecidableEq α] (U V S D : Finset α) (L : ℝ),
      U.Nonempty → V.Nonempty → 0 ≤ L →
      ((D.filter fun z =>
        ((U.card : ℝ) * (V.card : ℝ)) ^ 2 ≤
          L * (S.card : ℝ) ^ 2 * (tripleMultiplicity U V S z : ℝ)).card : ℝ) *
        ((U.card : ℝ) * (V.card : ℝ)) ≤ L * (S.card : ℝ) ^ 3 :=
  Impl.Incidence.ResidualProducts.AmbientTripleFibers.card_large_triple_fibers

theorem grid_paths_le_tripleMultiplicity :
    ∀ {α : Type} [CommGroup α] [DecidableEq α] (U V S : Finset α) (x y : α),
      (Targets.C06A4M6C.gridProductPaths U V S x y).card ≤
        tripleMultiplicity U V S (x * y) :=
  Impl.Incidence.ResidualProducts.AmbientTripleFibers.grid_paths_le_tripleMultiplicity

open Targets.C06A4M6C (goodGridProducts)

/-- The two remaining child conclusions, together with the fiber count above, give R22. -/
theorem extract_from_sampling_and_moment
    (selectRows :
    ∀ {ι β γ : Type} [DecidableEq ι] [DecidableEq β] [DecidableEq γ]
      (U : Finset ι) (Y : Finset β) (N : β → Finset ι) (K : ℝ)
      (f : β × β → γ) (D : Finset γ),
      U.Nonempty → Y.Nonempty → 1 ≤ K →
      (∀ x ∈ Y, N x ⊆ U) →
      (∀ x ∈ Y, (U.card : ℝ) ≤ (2 * K) * ((N x).card : ℝ)) →
      ∃ W ⊆ Y, W.Nonempty ∧ (Y.card : ℝ) ≤ (32 * K ^ 4) * (W.card : ℝ) ∧
        ((((W ×ˢ W).image f) ∩ D).card : ℝ) ≤
          (32 * K ^ 4) * cappedFourthMoment U Y N f D)
    (sparseMoment :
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
        ∃ Y ⊆ V, Y.Nonempty ∧
          (Y.card : ℝ) ≥ c * K ^ (-C) * (V.card : ℝ) ∧
          cappedFourthMoment U Y (fun x => U.filter fun a => (a, x) ∈ G)
            (fun p => p.1 * p.2) (sparseRareProducts U V S (C * K ^ C)) *
            ((U.card : ℝ) * (V.card : ℝ)) ≤ C * K ^ C * (S.card : ℝ) ^ 3) :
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
        ∃ X ⊆ V, X.Nonempty ∧
          (X.card : ℝ) ≥ c * K ^ (-C) * (V.card : ℝ) ∧
          let hard := ((X ×ˢ X).filter fun p =>
            (U.card : ℝ) * (S.card : ℝ) ^ 3 <
              (((U.filter fun a => (a, p.1) ∈ G ∧ (a, p.2) ∈ G).card : ℝ) ^ 2 *
                (V.card : ℝ) ^ 3) ∧
            (((V ×ˢ V).filter fun q => q.1 * q.2 = p.1 * p.2).card : ℝ) *
              (S.card : ℝ) ^ 3 < (U.card : ℝ) * (V.card : ℝ) ^ 3).image
              fun p => p.1 * p.2
          ((hard \ goodGridProducts U V S V (C * K ^ C)).card : ℝ) *
            ((U.card : ℝ) * (V.card : ℝ)) ≤ C * K ^ C * (S.card : ℝ) ^ 3 := by
  classical
  obtain ⟨c, C, hc, hC, hcore⟩ := sparseMoment
  let E : ℝ := 33 * C + 4
  have hE : 0 < E := by dsimp [E]; linarith
  refine ⟨c / 32, E, by positivity, hE, ?_⟩
  intro α _ _ U V G K S missing hG hU hV hK hdens hrow hcol hlo hhi hlabels hexpand hmissing
  have hKp : 0 < K := zero_lt_one.trans_le hK
  have hVE : 0 ≤ (V.card : ℝ) := Nat.cast_nonneg _
  let uv : ℝ := (U.card : ℝ) * (V.card : ℝ)
  let s : ℝ := S.card
  let L : ℝ := C * K ^ C
  let T : ℝ := 32 * K ^ 4
  let D := sparseRareProducts U V S L
  let N (x : α) := U.filter fun a => (a, x) ∈ G
  have huv : 0 ≤ uv := by dsimp [uv]; positivity
  have hs : 0 ≤ s := Nat.cast_nonneg _
  have hL : 0 ≤ L := mul_nonneg hC.le (Real.rpow_nonneg hKp.le _)
  have hT : 0 < T := by dsimp [T]; positivity
  obtain ⟨Y, hYV, hY, hYsize, hmoment⟩ :=
    hcore U V G K hG hU hV hK hdens hrow hcol hlo hhi hlabels hexpand hmissing
  change cappedFourthMoment U Y N (fun p => p.1 * p.2) D * uv ≤ L * s ^ 3 at hmoment
  have hfib (x : α) : G.filter (fun p => p.2 = x) = N x ×ˢ {x} := by
    ext ⟨a,b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, N]
    constructor
    · rintro ⟨hg, rfl⟩
      exact ⟨⟨(Finset.mem_product.mp (hG hg)).1, hg⟩, rfl⟩
    · rintro ⟨⟨_, hg⟩, rfl⟩
      exact ⟨hg, rfl⟩
  have hdegree (x : α) (hx : x ∈ Y) :
      (U.card : ℝ) ≤ (2 * K) * ((N x).card : ℝ) := by
    have he := hcol x (hYV hx)
    rw [hfib x] at he
    simpa [Finset.card_product, mul_comm] using he
  obtain ⟨W, hWY, hW, hWsize, hcount⟩ := selectRows U Y N K (fun p => p.1 * p.2) D
    hU hY hK (fun x _ => Finset.filter_subset _ _) hdegree
  have hWV := hWY.trans hYV
  change (Y.card : ℝ) ≤ T * (W.card : ℝ) at hWsize
  change (((prodset W W) ∩ D).card : ℝ) ≤ T * cappedFourthMoment U Y N (fun p => p.1 * p.2) D at hcount
  have hfour : K ^ (4 : ℝ) = K ^ (4 : ℕ) := Real.rpow_natCast K 4
  have hdecay : K ^ (4 : ℕ) * K ^ (-E) ≤ K ^ (-C) := calc
    _ = K ^ ((4 : ℝ) + -E) := by rw [Real.rpow_add hKp, hfour]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hK (by dsimp [E]; linarith)
  have hsize : c / 32 * K ^ (-E) * (V.card : ℝ) ≤ (W.card : ℝ) := by
    apply (mul_le_mul_left hT).mp
    calc
      T * (c / 32 * K ^ (-E) * (V.card : ℝ)) =
          (c * (K ^ (4 : ℕ) * K ^ (-E))) * (V.card : ℝ) := by dsimp [T]; ring
      _ ≤ c * K ^ (-C) * (V.card : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdecay hc.le) hVE
      _ ≤ (Y.card : ℝ) := hYsize
      _ ≤ _ := hWsize
  refine ⟨W, hWV, hW, hsize, ?_⟩
  intro hard
  let Q := (prodset V V).filter fun z => uv ^ 2 ≤ L * s ^ 2 * (tripleMultiplicity U V S z : ℝ)
  have hbig : (Q.card : ℝ) * uv ≤ L * s ^ 3 :=
    card_large_triple_fibers U V S (prodset V V) L hU hV hL
  have hcover : (hard \ goodGridProducts U V S V (E * K ^ E)) ⊆ (prodset W W ∩ D) ∪ Q := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hz).1
    obtain ⟨hpair, _, hrare⟩ := Finset.mem_filter.mp hp
    have hw : p.1 * p.2 ∈ prodset W W := Finset.mem_image.mpr ⟨p, hpair, rfl⟩
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hpair
    have hv : p.1 * p.2 ∈ prodset V V :=
      Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr ⟨hWV hx, hWV hy⟩, rfl⟩
    by_cases hb : uv ^ 2 ≤ L * s ^ 2 * (tripleMultiplicity U V S (p.1 * p.2) : ℝ)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hb⟩)
    · apply Finset.mem_union_left _
      exact Finset.mem_inter.mpr ⟨hw, Finset.mem_filter.mpr ⟨hv, hrare, lt_of_not_ge hb⟩⟩
  have hcard : ((hard \ goodGridProducts U V S V (E * K ^ E)).card : ℝ) ≤
      ((prodset W W ∩ D).card : ℝ) + (Q.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hthin : ((prodset W W ∩ D).card : ℝ) * uv ≤ T * (L * s ^ 3) := calc
    _ ≤ (T * cappedFourthMoment U Y N (fun p => p.1 * p.2) D) * uv :=
      mul_le_mul_of_nonneg_right hcount huv
    _ = T * (cappedFourthMoment U Y N (fun p => p.1 * p.2) D * uv) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hmoment hT.le
  have hcoef : (T + 1) * L ≤ E * K ^ E := calc
    (T + 1) * L ≤ (33 * K ^ (4 : ℕ)) * L := by
      apply mul_le_mul_of_nonneg_right _ hL
      have h := one_le_pow₀ hK (n := 4)
      dsimp [T]
      linarith
    _ = (33 * C) * K ^ (C + 4) := by
      rw [Real.rpow_add hKp, hfour]
      dsimp [L]
      ring
    _ ≤ E * K ^ E := mul_le_mul (by dsimp [E]; linarith)
      (Real.rpow_le_rpow_of_exponent_le hK (by dsimp [E]; linarith))
      (Real.rpow_nonneg hKp.le _) hE.le
  calc
    _ ≤ (((prodset W W ∩ D).card : ℝ) + (Q.card : ℝ)) * uv :=
      mul_le_mul_of_nonneg_right hcard huv
    _ = ((prodset W W ∩ D).card : ℝ) * uv + (Q.card : ℝ) * uv := add_mul _ _ _
    _ ≤ T * (L * s ^ 3) + L * s ^ 3 := add_le_add hthin hbig
    _ = ((T + 1) * L) * s ^ 3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (pow_nonneg hs 3)

end Targets.R22A
