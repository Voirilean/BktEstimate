import BktEstimate.Specs.MainStatement
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sigma

namespace Impl.Combinatorics.BalogSzemerediGowers

open scoped BigOperators

private lemma rpow_neg_five_le_inv {K : ℝ} (hK : 1 ≤ K) :
    K ^ (-(5 : ℝ)) ≤ K⁻¹ := by
  have hKpos : 0 < K := lt_of_lt_of_le one_pos hK
  rw [Real.rpow_neg hKpos.le]
  have h5 : K ^ (5 : ℝ) = K ^ (5 : ℕ) := by norm_cast
  rw [h5]
  have hle : K ≤ K ^ (5 : ℕ) := by
    calc K = K ^ (1 : ℕ) := (pow_one K).symm
      _ ≤ K ^ (5 : ℕ) := pow_le_pow_right₀ hK (by norm_num)
  exact inv_anti₀ hKpos hle

private lemma rpow_neg_five_eq_inv_pow {K : ℝ} (hK : 0 < K) :
    K ^ (-(5 : ℝ)) = (K ^ (5 : ℕ))⁻¹ := by
  rw [Real.rpow_neg hK.le]
  congr 1
  norm_cast

private lemma card_product_filter_eq_sum_left {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (P : α → β → Prop) [DecidableRel P] :
    ((A ×ˢ B).filter fun p => P p.1 p.2).card = ∑ a ∈ A, (B.filter fun b => P a b).card := by
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact (Finset.card_filter (fun b => P a b) B).symm

private lemma card_product_filter_eq_sum_right {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (P : α → β → Prop) [DecidableRel P] :
    ((A ×ˢ B).filter fun p => P p.1 p.2).card = ∑ b ∈ B, (A.filter fun a => P a b).card := by
  rw [Finset.card_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun b _ => ?_
  exact (Finset.card_filter (fun a => P a b) A).symm

private lemma sum_filter_left_eq_sum_filter_right {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (P : α → β → Prop) [DecidableRel P] :
    ∑ a ∈ A, (B.filter fun b => P a b).card = ∑ b ∈ B, (A.filter fun a => P a b).card :=
  (card_product_filter_eq_sum_left A B P).symm.trans (card_product_filter_eq_sum_right A B P)

/-- Pruning vertices in `A` of degree below `|B| / (2K)` preserves at least half the edges. -/
private lemma prune_low_degree {α β : Type} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (G : Finset (α × β)) (K : ℝ)
    (hG : G ⊆ A ×ˢ B) (hK : 1 ≤ K)
    (hGcard : (G.card : ℝ) ≥ (A.card : ℝ) * (B.card : ℝ) / K) :
    let A_good := A.filter fun a => (B.card : ℝ) / (2 * K) ≤ ((B.filter fun b => (a, b) ∈ G).card : ℝ)
    (A.card : ℝ) * (B.card : ℝ) / (2 * K) ≤ (((A_good ×ˢ B).filter fun p => p ∈ G).card : ℝ) := by
  intro A_good
  have hK_pos : (0 : ℝ) < K := lt_of_lt_of_le one_pos hK
  let dA : α → ℕ := fun a => (B.filter fun b => (a, b) ∈ G).card
  have hA_good_sub : A_good ⊆ A := Finset.filter_subset _ _
  have hG_eq : G = (A ×ˢ B).filter fun p => p ∈ G := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨fun hp => ⟨Finset.mem_product.mp (hG hp), hp⟩, fun ⟨_, hp⟩ => hp⟩
  have hG_card_sum : G.card = ∑ a ∈ A, dA a := by
    rw [hG_eq]
    exact card_product_filter_eq_sum_left A B (fun a b => (a, b) ∈ G)
  have hG₁_card_sum : ((A_good ×ˢ B).filter fun p => p ∈ G).card = ∑ a ∈ A_good, dA a :=
    card_product_filter_eq_sum_left A_good B (fun a b => (a, b) ∈ G)
  have hG_split :
      (G.card : ℝ) = (((A_good ×ˢ B).filter fun p => p ∈ G).card : ℝ) + ∑ a ∈ A \ A_good, (dA a : ℝ) := by
    have hnat : G.card = ((A_good ×ˢ B).filter fun p => p ∈ G).card + ∑ a ∈ A \ A_good, dA a := by
      rw [hG_card_sum, hG₁_card_sum]
      exact (Finset.sum_sdiff hA_good_sub).symm.trans (add_comm _ _)
    exact_mod_cast hnat
  have hbad_sum : ∑ a ∈ A \ A_good, (dA a : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) / (2 * K) := by
    have hle : ∀ a ∈ A \ A_good, (dA a : ℝ) ≤ (B.card : ℝ) / (2 * K) := by
      intro a ha
      rcases Finset.mem_sdiff.mp ha with ⟨haA, ha_not⟩
      simp only [A_good, Finset.mem_filter, not_and] at ha_not
      exact le_of_lt (lt_of_not_ge (ha_not haA))
    calc ∑ a ∈ A \ A_good, (dA a : ℝ)
        ≤ ∑ _ ∈ A \ A_good, (B.card : ℝ) / (2 * K) := Finset.sum_le_sum hle
      _ = ((A \ A_good).card : ℝ) * ((B.card : ℝ) / (2 * K)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (A.card : ℝ) * ((B.card : ℝ) / (2 * K)) := by
          gcongr
          exact Finset.sdiff_subset
      _ = (A.card : ℝ) * (B.card : ℝ) / (2 * K) := by ring
  have hhalf : (A.card : ℝ) * (B.card : ℝ) / K = 2 * ((A.card : ℝ) * (B.card : ℝ) / (2 * K)) := by
    ring
  linarith only [hGcard, hG_split, hbad_sum, hhalf]

/-- Averaging over `b ∈ B` finds a neighborhood `A₁ = N₁(b₀)` of size `≥ |A|/(3K)` with few low-codegree pairs. -/
private lemma exists_good_seed {α β : Type} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (G : Finset (α × β)) (K : ℝ)
    (A_good : Finset α) (hB : B.Nonempty) (hK : 1 ≤ K)
    (hG₁_card : (A.card : ℝ) * (B.card : ℝ) / (2 * K) ≤
      (((A_good ×ˢ B).filter fun p => p ∈ G).card : ℝ)) :
    let codeg : α → α → ℕ := fun a₁ a₂ =>
      (B.filter fun b => (a₁, b) ∈ G ∧ (a₂, b) ∈ G).card
    let S : Finset (α × α) :=
      (A ×ˢ A).filter fun p => (codeg p.1 p.2 : ℝ) < (1 / (128 * K ^ 3)) * (B.card : ℝ)
    ∃ b₀ ∈ B,
      let A₁ := A_good.filter fun a => (a, b₀) ∈ G
      (A.card : ℝ) / (3 * K) ≤ (A₁.card : ℝ) ∧
      (((A₁ ×ˢ A₁).filter (· ∈ S)).card : ℝ) ≤ (1 / (16 * K)) * (A₁.card : ℝ) ^ 2 := by
  intro codeg S
  have hK_pos : (0 : ℝ) < K := lt_of_lt_of_le one_pos hK
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  let N₁ : β → Finset α := fun b => A_good.filter fun a => (a, b) ∈ G
  let d₁ : β → ℕ := fun b => (N₁ b).card
  let G₁ := (A_good ×ˢ B).filter fun p => p ∈ G
  have hG₁_sum_B : G₁.card = ∑ b ∈ B, d₁ b :=
    card_product_filter_eq_sum_right A_good B (fun a b => (a, b) ∈ G)
  have hcs_B : (A.card : ℝ) ^ 2 * (B.card : ℝ) / (4 * K ^ 2) ≤
      ∑ b ∈ B, (d₁ b : ℝ) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq B (fun b => (d₁ b : ℝ)) (fun _ => (1 : ℝ))
    have hsum1 : (∑ b ∈ B, (d₁ b : ℝ) * 1) = (G₁.card : ℝ) := by
      simp only [mul_one]
      exact_mod_cast hG₁_sum_B.symm
    have hsum2 : (∑ _ ∈ B, (1 : ℝ) ^ 2) = (B.card : ℝ) := by simp
    rw [hsum1, hsum2] at hcs
    have hnonneg : 0 ≤ (A.card : ℝ) * (B.card : ℝ) / (2 * K) := by positivity
    have hG₁_sq : ((A.card : ℝ) * (B.card : ℝ) / (2 * K)) ^ 2 ≤ (G₁.card : ℝ) ^ 2 := by
      nlinarith only [hG₁_card, hnonneg]
    have hdiv : ((A.card : ℝ) * (B.card : ℝ) / (2 * K)) ^ 2 / (B.card : ℝ) =
        (A.card : ℝ) ^ 2 * (B.card : ℝ) / (4 * K ^ 2) := by
      field_simp
      ring
    rw [← hdiv]
    exact (div_le_iff₀ hB_pos).mpr (hG₁_sq.trans hcs)
  let badPairs : β → Finset (α × α) := fun b => (N₁ b ×ˢ N₁ b).filter (· ∈ S)
  have hbad_sum_B :
      ∑ b ∈ B, ((badPairs b).card : ℝ) ≤ (A.card : ℝ) ^ 2 * ((1 / (128 * K ^ 3)) * (B.card : ℝ)) := by
    have hnat : ∑ b ∈ B, (badPairs b).card ≤ ∑ p ∈ S, codeg p.1 p.2 := by
      calc ∑ b ∈ B, (badPairs b).card
          ≤ ∑ b ∈ B, (S.filter fun p => (p.1, b) ∈ G ∧ (p.2, b) ∈ G).card := by
            refine Finset.sum_le_sum fun b _ => Finset.card_le_card ?_
            intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hpN, hpS⟩
            rcases Finset.mem_product.mp hpN with ⟨hp1, hp2⟩
            exact Finset.mem_filter.mpr ⟨hpS,
              (Finset.mem_filter.mp hp1).2, (Finset.mem_filter.mp hp2).2⟩
        _ = ∑ p ∈ S, (B.filter fun b => (p.1, b) ∈ G ∧ (p.2, b) ∈ G).card :=
            sum_filter_left_eq_sum_filter_right B S (fun b p => (p.1, b) ∈ G ∧ (p.2, b) ∈ G)
        _ = ∑ p ∈ S, codeg p.1 p.2 := rfl
    have hreal : ∑ b ∈ B, ((badPairs b).card : ℝ) ≤ ∑ p ∈ S, (codeg p.1 p.2 : ℝ) := by
      exact_mod_cast hnat
    have hS_bound :
        ∑ p ∈ S, (codeg p.1 p.2 : ℝ) ≤ (S.card : ℝ) * ((1 / (128 * K ^ 3)) * (B.card : ℝ)) := by
      calc ∑ p ∈ S, (codeg p.1 p.2 : ℝ)
          ≤ ∑ _ ∈ S, (1 / (128 * K ^ 3)) * (B.card : ℝ) := by
            refine Finset.sum_le_sum fun p hp => le_of_lt (Finset.mem_filter.mp hp).2
        _ = (S.card : ℝ) * ((1 / (128 * K ^ 3)) * (B.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hS_card : (S.card : ℝ) ≤ (A.card : ℝ) ^ 2 := by
      have : S.card ≤ (A ×ˢ A).card := Finset.card_le_card (Finset.filter_subset _ _)
      rw [Finset.card_product, ← sq] at this
      exact_mod_cast this
    calc ∑ b ∈ B, ((badPairs b).card : ℝ)
        ≤ ∑ p ∈ S, (codeg p.1 p.2 : ℝ) := hreal
      _ ≤ (S.card : ℝ) * ((1 / (128 * K ^ 3)) * (B.card : ℝ)) := hS_bound
      _ ≤ (A.card : ℝ) ^ 2 * ((1 / (128 * K ^ 3)) * (B.card : ℝ)) := by gcongr
  let score : β → ℝ := fun b => (d₁ b : ℝ) ^ 2 - (16 * K) * ((badPairs b).card : ℝ)
  have hscore_sum : (B.card : ℝ) * ((A.card : ℝ) ^ 2 / (8 * K ^ 2)) ≤ ∑ b ∈ B, score b := by
    have hcoef : (16 * K) * ((A.card : ℝ) ^ 2 * ((1 / (128 * K ^ 3)) * (B.card : ℝ))) =
        (A.card : ℝ) ^ 2 * (B.card : ℝ) / (8 * K ^ 2) := by
      field_simp
      ring
    have hbad_scaled : (16 * K) * ∑ b ∈ B, ((badPairs b).card : ℝ) ≤
        (A.card : ℝ) ^ 2 * (B.card : ℝ) / (8 * K ^ 2) := by
      rw [← hcoef]
      exact mul_le_mul_of_nonneg_left hbad_sum_B (by positivity)
    have hsum_eq : ∑ b ∈ B, score b =
        ∑ b ∈ B, (d₁ b : ℝ) ^ 2 - (16 * K) * ∑ b ∈ B, ((badPairs b).card : ℝ) := by
      simp only [score, Finset.sum_sub_distrib, Finset.mul_sum]
    have hhalves : (B.card : ℝ) * ((A.card : ℝ) ^ 2 / (8 * K ^ 2)) =
        (A.card : ℝ) ^ 2 * (B.card : ℝ) / (4 * K ^ 2) -
          (A.card : ℝ) ^ 2 * (B.card : ℝ) / (8 * K ^ 2) := by ring
    linarith only [hcs_B, hbad_scaled, hsum_eq, hhalves]
  obtain ⟨b₀, hb₀B, hb₀max⟩ := Finset.exists_max_image B score hB
  have hb₀_score : (A.card : ℝ) ^ 2 / (8 * K ^ 2) ≤ score b₀ := by
    have hsum_le : ∑ b ∈ B, score b ≤ (B.card : ℝ) * score b₀ := by
      have := Finset.sum_le_sum fun b hb => hb₀max b hb
      simpa [Finset.sum_const, nsmul_eq_mul] using this
    exact le_of_mul_le_mul_left (hscore_sum.trans hsum_le) hB_pos
  refine ⟨b₀, hb₀B, ?_, ?_⟩
  · have hnonneg : 0 ≤ (16 * K) * ((badPairs b₀).card : ℝ) := by positivity
    have hA₁_sq : (A.card : ℝ) ^ 2 / (8 * K ^ 2) ≤ ((N₁ b₀).card : ℝ) ^ 2 := by
      dsimp only [score, d₁] at hb₀_score
      linarith only [hb₀_score, hnonneg]
    have hsq_le : ((A.card : ℝ) / (3 * K)) ^ 2 ≤ ((N₁ b₀).card : ℝ) ^ 2 := by
      have h9 : ((A.card : ℝ) / (3 * K)) ^ 2 = (A.card : ℝ) ^ 2 / (9 * K ^ 2) := by ring
      have h89 : (A.card : ℝ) ^ 2 / (9 * K ^ 2) ≤ (A.card : ℝ) ^ 2 / (8 * K ^ 2) := by
        gcongr
        norm_num
      exact h9.trans_le (h89.trans hA₁_sq)
    have hnonneg1 : 0 ≤ (A.card : ℝ) / (3 * K) := by positivity
    have hnonneg2 : (0 : ℝ) ≤ (N₁ b₀).card := Nat.cast_nonneg _
    nlinarith only [hsq_le, hnonneg1, hnonneg2]
  · have hscore_nonneg : 0 ≤ score b₀ := le_trans (by positivity) hb₀_score
    have hmul : (16 * K) * ((badPairs b₀).card : ℝ) ≤ ((N₁ b₀).card : ℝ) ^ 2 := by
      dsimp only [score, d₁] at hscore_nonneg
      linarith only [hscore_nonneg]
    calc ((badPairs b₀).card : ℝ)
        = (1 / (16 * K)) * ((16 * K) * ((badPairs b₀).card : ℝ)) := by field_simp
      _ ≤ (1 / (16 * K)) * ((N₁ b₀).card : ℝ) ^ 2 := by gcongr

/-- From a clean seed `A₁`, extract `A' ⊆ A₁` and `B' ⊆ B` with many length-3 paths for all `(a', b')`. -/
private lemma bipartite_path3_from_seed {α β : Type} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (G : Finset (α × β)) (K : ℝ)
    (A₁ : Finset α) (hA : A.Nonempty) (hB : B.Nonempty) (hK : 1 ≤ K)
    (hA₁_sub : A₁ ⊆ A)
    (hA₁_deg : ∀ a ∈ A₁, (B.card : ℝ) / (2 * K) ≤ ((B.filter fun b => (a, b) ∈ G).card : ℝ))
    (hA₁_card : (A.card : ℝ) / (3 * K) ≤ (A₁.card : ℝ))
    (hbad_le :
      let codeg : α → α → ℕ := fun a₁ a₂ =>
        (B.filter fun b => (a₁, b) ∈ G ∧ (a₂, b) ∈ G).card
      let S : Finset (α × α) :=
        (A ×ˢ A).filter fun p => (codeg p.1 p.2 : ℝ) < (1 / (128 * K ^ 3)) * (B.card : ℝ)
      (((A₁ ×ˢ A₁).filter (· ∈ S)).card : ℝ) ≤ (1 / (16 * K)) * (A₁.card : ℝ) ^ 2) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, A'.Nonempty ∧ B'.Nonempty ∧
      (A'.card : ℝ) ≥ (1 / 4096 : ℝ) * K ^ (-(5 : ℝ)) * (A.card : ℝ) ∧
      (B'.card : ℝ) ≥ (1 / 4096 : ℝ) * K ^ (-(5 : ℝ)) * (B.card : ℝ) ∧
      ∀ a' ∈ A', ∀ b' ∈ B',
        (((B ×ˢ A).filter fun p => (a', p.1) ∈ G ∧ (p.2, p.1) ∈ G ∧ (p.2, b') ∈ G).card : ℝ) ≥
          (1 / 4096 : ℝ) * K ^ (-(5 : ℝ)) * (A.card : ℝ) * (B.card : ℝ) := by
  dsimp only at hbad_le
  have hK_pos : (0 : ℝ) < K := lt_of_lt_of_le one_pos hK
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have hA₁_pos : (0 : ℝ) < (A₁.card : ℝ) := lt_of_lt_of_le (by positivity) hA₁_card
  let codeg : α → α → ℕ := fun a₁ a₂ =>
    (B.filter fun b => (a₁, b) ∈ G ∧ (a₂, b) ∈ G).card
  let S : Finset (α × α) :=
    (A ×ˢ A).filter fun p => (codeg p.1 p.2 : ℝ) < (1 / (128 * K ^ 3)) * (B.card : ℝ)
  let badDeg : α → ℕ := fun a' => (A₁.filter fun a => (a', a) ∈ S).card
  have hbadDeg_sum : ∑ a' ∈ A₁, badDeg a' = ((A₁ ×ˢ A₁).filter (· ∈ S)).card :=
    (card_product_filter_eq_sum_left A₁ A₁ (fun a' a => (a', a) ∈ S)).symm
  let A' : Finset α := A₁.filter fun a' => (badDeg a' : ℝ) ≤ (1 / (8 * K)) * (A₁.card : ℝ)
  have hA'_sub_A₁ : A' ⊆ A₁ := Finset.filter_subset _ _
  have hA'_sub : A' ⊆ A := hA'_sub_A₁.trans hA₁_sub
  have hA'_card_ge : (A₁.card : ℝ) / 2 ≤ (A'.card : ℝ) := by
    have hsdiff : ((A₁ \ A').card : ℝ) * ((1 / (8 * K)) * (A₁.card : ℝ)) ≤
        (1 / (16 * K)) * (A₁.card : ℝ) ^ 2 := by
      have h1 : ((A₁ \ A').card : ℝ) * ((1 / (8 * K)) * (A₁.card : ℝ)) ≤
          ∑ a' ∈ A₁ \ A', (badDeg a' : ℝ) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun a' ha' => ?_
        rcases Finset.mem_sdiff.mp ha' with ⟨ha'1, ha'not⟩
        simp only [A', Finset.mem_filter, not_and] at ha'not
        exact le_of_lt (lt_of_not_ge (ha'not ha'1))
      have h2 : ∑ a' ∈ A₁ \ A', (badDeg a' : ℝ) ≤ ∑ a' ∈ A₁, (badDeg a' : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => Nat.cast_nonneg _
      have h3 : ∑ a' ∈ A₁, (badDeg a' : ℝ) = (((A₁ ×ˢ A₁).filter (· ∈ S)).card : ℝ) := by
        exact_mod_cast hbadDeg_sum
      exact h1.trans (h2.trans (h3.trans_le hbad_le))
    have hsdiff_le : ((A₁ \ A').card : ℝ) ≤ (A₁.card : ℝ) / 2 := by
      have hden : 0 < (1 / (8 * K)) * (A₁.card : ℝ) := by positivity
      have hmul : ((A₁ \ A').card : ℝ) * ((1 / (8 * K)) * (A₁.card : ℝ)) ≤
          ((A₁.card : ℝ) / 2) * ((1 / (8 * K)) * (A₁.card : ℝ)) := by
        calc ((A₁ \ A').card : ℝ) * ((1 / (8 * K)) * (A₁.card : ℝ))
            ≤ (1 / (16 * K)) * (A₁.card : ℝ) ^ 2 := hsdiff
          _ = ((A₁.card : ℝ) / 2) * ((1 / (8 * K)) * (A₁.card : ℝ)) := by ring
      exact le_of_mul_le_mul_right hmul hden
    have hsplit : (A₁.card : ℝ) = (A'.card : ℝ) + ((A₁ \ A').card : ℝ) := by
      have hnat : A₁.card = A'.card + (A₁ \ A').card := by
        rw [Finset.card_sdiff hA'_sub_A₁, add_comm]
        exact (Nat.sub_add_cancel (Finset.card_le_card hA'_sub_A₁)).symm
      exact_mod_cast hnat
    linarith only [hsdiff_le, hsplit]
  have hA'_ne : A'.Nonempty := by
    rw [← Finset.card_pos, ← Nat.cast_pos (α := ℝ)]
    linarith only [hA'_card_ge, hA₁_pos]
  have hA'_bound : (1 / 4096 : ℝ) * K ^ (-(5 : ℝ)) * (A.card : ℝ) ≤ (A'.card : ℝ) := by
    have hpow := rpow_neg_five_le_inv hK
    calc (1 / 4096 : ℝ) * K ^ (-(5 : ℝ)) * (A.card : ℝ)
        ≤ (1 / 4096 : ℝ) * K⁻¹ * (A.card : ℝ) := by gcongr
      _ ≤ (1 / 6 : ℝ) * K⁻¹ * (A.card : ℝ) := by
          gcongr
          norm_num
      _ = ((A.card : ℝ) / (3 * K)) / 2 := by ring
      _ ≤ (A₁.card : ℝ) / 2 := by gcongr
      _ ≤ (A'.card : ℝ) := hA'_card_ge
  let N_A₁ : β → Finset α := fun b' => A₁.filter fun a => (a, b') ∈ G
  let B' : Finset β := B.filter fun b' => (A₁.card : ℝ) / (4 * K) ≤ ((N_A₁ b').card : ℝ)
  have hB'_sub : B' ⊆ B := Finset.filter_subset _ _
  have hNA₁_sum :
      ∑ b' ∈ B, (N_A₁ b').card = ∑ a ∈ A₁, (B.filter fun b => (a, b) ∈ G).card :=
    (sum_filter_left_eq_sum_filter_right A₁ B (fun a b' => (a, b') ∈ G)).symm
  have hNA₁_lower : (A₁.card : ℝ) * (B.card : ℝ) / (2 * K) ≤
      ∑ b' ∈ B, ((N_A₁ b').card : ℝ) := by
    have hcast :
        ∑ b' ∈ B, ((N_A₁ b').card : ℝ) =
          ∑ a ∈ A₁, ((B.filter fun b => (a, b) ∈ G).card : ℝ) := by
      exact_mod_cast hNA₁_sum
    rw [hcast]
    calc (A₁.card : ℝ) * (B.card : ℝ) / (2 * K)
        = ∑ _ ∈ A₁, (B.card : ℝ) / (2 * K) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ ∑ a ∈ A₁, ((B.filter fun b => (a, b) ∈ G).card : ℝ) :=
          Finset.sum_le_sum hA₁_deg
  have hNA₁_upper : ∑ b' ∈ B, ((N_A₁ b').card : ℝ) ≤
      (B'.card : ℝ) * (A₁.card : ℝ) + (B.card : ℝ) * ((A₁.card : ℝ) / (4 * K)) := by
    have hsplit : ∑ b' ∈ B, ((N_A₁ b').card : ℝ) =
        ∑ b' ∈ B', ((N_A₁ b').card : ℝ) + ∑ b' ∈ B \ B', ((N_A₁ b').card : ℝ) := by
      have hnat : ∑ b' ∈ B, (N_A₁ b').card =
          ∑ b' ∈ B', (N_A₁ b').card + ∑ b' ∈ B \ B', (N_A₁ b').card :=
        (Finset.sum_sdiff hB'_sub).symm.trans (add_comm _ _)
      exact_mod_cast hnat
    rw [hsplit]
    have h1 : ∑ b' ∈ B', ((N_A₁ b').card : ℝ) ≤ (B'.card : ℝ) * (A₁.card : ℝ) := by
      calc ∑ b' ∈ B', ((N_A₁ b').card : ℝ)
          ≤ ∑ _ ∈ B', (A₁.card : ℝ) := by
            refine Finset.sum_le_sum fun b' _ => ?_
            exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        _ = (B'.card : ℝ) * (A₁.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ b' ∈ B \ B', ((N_A₁ b').card : ℝ) ≤ (B.card : ℝ) * ((A₁.card : ℝ) / (4 * K)) := by
      calc ∑ b' ∈ B \ B', ((N_A₁ b').card : ℝ)
          ≤ ∑ _ ∈ B \ B', (A₁.card : ℝ) / (4 * K) := by
            refine Finset.sum_le_sum fun b' hb' => ?_
            rcases Finset.mem_sdiff.mp hb' with ⟨hb'B, hb'not⟩
            simp only [B', Finset.mem_filter, not_and] at hb'not
            exact le_of_lt (lt_of_not_ge (hb'not hb'B))
        _ = ((B \ B').card : ℝ) * ((A₁.card : ℝ) / (4 * K)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (B.card : ℝ) * ((A₁.card : ℝ) / (4 * K)) := by
            gcongr
            exact Finset.sdiff_subset
    exact add_le_add h1 h2
  have hB'_card_ge : (B.card : ℝ) / (4 * K) ≤ (B'.card : ℝ) := by
    have htot := hNA₁_lower.trans hNA₁_upper
    have hmul : ((B.card : ℝ) / (4 * K)) * (A₁.card : ℝ) ≤ (B'.card : ℝ) * (A₁.card : ℝ) := by
      have hring1 : (A₁.card : ℝ) * (B.card : ℝ) / (2 * K) -
          (B.card : ℝ) * ((A₁.card : ℝ) / (4 * K)) =
          ((B.card : ℝ) / (4 * K)) * (A₁.card : ℝ) := by ring
      linarith only [htot, hring1]
    exact le_of_mul_le_mul_right hmul hA₁_pos
  have hB'_ne : B'.Nonempty := by
    rw [← Finset.card_pos, ← Nat.cast_pos (α := ℝ)]
    have : 0 < (B.card : ℝ) / (4 * K) := by positivity
    linarith only [hB'_card_ge, this]
  have hB'_bound : (1 / 4096 : ℝ) * K ^ (-(5 : ℝ)) * (B.card : ℝ) ≤ (B'.card : ℝ) := by
    have hpow := rpow_neg_five_le_inv hK
    calc (1 / 4096 : ℝ) * K ^ (-(5 : ℝ)) * (B.card : ℝ)
        ≤ (1 / 4096 : ℝ) * K⁻¹ * (B.card : ℝ) := by gcongr
      _ ≤ (1 / 4 : ℝ) * K⁻¹ * (B.card : ℝ) := by
          gcongr
          norm_num
      _ = (B.card : ℝ) / (4 * K) := by ring
      _ ≤ (B'.card : ℝ) := hB'_card_ge
  refine ⟨A', hA'_sub, B', hB'_sub, hA'_ne, hB'_ne, hA'_bound, hB'_bound, ?_⟩
  intro a' ha' b' hb'
  have ha'_A₁ : a' ∈ A₁ := hA'_sub_A₁ ha'
  have ha'_A : a' ∈ A := hA₁_sub ha'_A₁
  let goodA : Finset α := (N_A₁ b').filter fun a => (a', a) ∉ S
  have hgoodA_sub_A₁ : goodA ⊆ A₁ := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hgoodA_sub_A : goodA ⊆ A := hgoodA_sub_A₁.trans hA₁_sub
  have hgoodA_card : (A₁.card : ℝ) / (8 * K) ≤ (goodA.card : ℝ) := by
    have hsplit_sub : N_A₁ b' ⊆ goodA ∪ A₁.filter (fun a => (a', a) ∈ S) := by
      intro a ha
      by_cases hS : (a', a) ∈ S
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, hS⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, hS⟩)
    have hcard_le : ((N_A₁ b').card : ℝ) ≤ (goodA.card : ℝ) + (badDeg a' : ℝ) := by
      have hnat : (N_A₁ b').card ≤ goodA.card + badDeg a' :=
        (Finset.card_le_card hsplit_sub).trans (Finset.card_union_le _ _)
      exact_mod_cast hnat
    have hb'_deg : (A₁.card : ℝ) / (4 * K) ≤ ((N_A₁ b').card : ℝ) :=
      (Finset.mem_filter.mp hb').2
    have ha'_bad : (badDeg a' : ℝ) ≤ (1 / (8 * K)) * (A₁.card : ℝ) :=
      (Finset.mem_filter.mp ha').2
    have hhalf : (A₁.card : ℝ) / (4 * K) - (1 / (8 * K)) * (A₁.card : ℝ) =
        (A₁.card : ℝ) / (8 * K) := by ring
    linarith only [hcard_le, hb'_deg, ha'_bad, hhalf]
  have hpath_sub :
      (B ×ˢ goodA).filter (fun p => (a', p.1) ∈ G ∧ (p.2, p.1) ∈ G) ⊆
      (B ×ˢ A).filter (fun p => (a', p.1) ∈ G ∧ (p.2, p.1) ∈ G ∧ (p.2, b') ∈ G) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_prod, h1, h2⟩
    rcases Finset.mem_product.mp hp_prod with ⟨hpB, hpa⟩
    have ha_N : p.2 ∈ N_A₁ b' := (Finset.mem_filter.mp hpa).1
    have h3 : (p.2, b') ∈ G := (Finset.mem_filter.mp ha_N).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpB, hgoodA_sub_A hpa⟩, h1, h2, h3⟩
  have hsum_codeg :
      ((B ×ˢ goodA).filter (fun p => (a', p.1) ∈ G ∧ (p.2, p.1) ∈ G)).card =
        ∑ a ∈ goodA, codeg a' a :=
    card_product_filter_eq_sum_right B goodA (fun b a => (a', b) ∈ G ∧ (a, b) ∈ G)
  have hcodeg_lb : ∀ a ∈ goodA, (1 / (128 * K ^ 3)) * (B.card : ℝ) ≤ (codeg a' a : ℝ) := by
    intro a ha
    have ha_A : a ∈ A := hgoodA_sub_A ha
    have ha_notS : (a', a) ∉ S := (Finset.mem_filter.mp ha).2
    simp only [S, Finset.mem_filter, Finset.mem_product, not_and] at ha_notS
    exact not_lt.mp (ha_notS ⟨ha'_A, ha_A⟩)
  have hP_card : (goodA.card : ℝ) * ((1 / (128 * K ^ 3)) * (B.card : ℝ)) ≤
      (((B ×ˢ A).filter fun p => (a', p.1) ∈ G ∧ (p.2, p.1) ∈ G ∧ (p.2, b') ∈ G).card : ℝ) := by
    have h1 : (goodA.card : ℝ) * ((1 / (128 * K ^ 3)) * (B.card : ℝ)) ≤
        ∑ a ∈ goodA, (codeg a' a : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hcodeg_lb
    have h2 : ∑ a ∈ goodA, (codeg a' a : ℝ) ≤
        (((B ×ˢ A).filter fun p => (a', p.1) ∈ G ∧ (p.2, p.1) ∈ G ∧ (p.2, b') ∈ G).card : ℝ) := by
      have hnat : ∑ a ∈ goodA, codeg a' a ≤
          ((B ×ˢ A).filter fun p => (a', p.1) ∈ G ∧ (p.2, p.1) ∈ G ∧ (p.2, b') ∈ G).card := by
        rw [← hsum_codeg]
        exact Finset.card_le_card hpath_sub
      exact_mod_cast hnat
    exact h1.trans h2
  have hfinal_lb :
      (1 / 4096 : ℝ) * K ^ (-(5 : ℝ)) * (A.card : ℝ) * (B.card : ℝ) ≤
        (goodA.card : ℝ) * ((1 / (128 * K ^ 3)) * (B.card : ℝ)) := by
    have hgood_A : (A.card : ℝ) / (24 * K ^ 2) ≤ (goodA.card : ℝ) := by
      calc (A.card : ℝ) / (24 * K ^ 2)
          = ((A.card : ℝ) / (3 * K)) / (8 * K) := by ring
        _ ≤ (A₁.card : ℝ) / (8 * K) := by gcongr
        _ ≤ (goodA.card : ℝ) := hgoodA_card
    have hpow : K ^ (-(5 : ℝ)) = (K ^ (5 : ℕ))⁻¹ := rpow_neg_five_eq_inv_pow hK_pos
    have hcoef : (1 / 4096 : ℝ) * K ^ (-(5 : ℝ)) * (A.card : ℝ) * (B.card : ℝ) ≤
        ((A.card : ℝ) / (24 * K ^ 2)) * ((1 / (128 * K ^ 3)) * (B.card : ℝ)) := by
      rw [hpow]
      have hid : ((A.card : ℝ) / (24 * K ^ 2)) * ((1 / (128 * K ^ 3)) * (B.card : ℝ)) =
          (1 / 3072 : ℝ) * (K ^ (5 : ℕ))⁻¹ * (A.card : ℝ) * (B.card : ℝ) := by
        field_simp
        ring
      rw [hid]
      gcongr
      norm_num
    exact hcoef.trans (by gcongr)
  exact hfinal_lb.trans hP_card

/-- Bipartite path-of-length-3 lemma (core of Gowers' Balog-Szemerédi proof). -/
theorem bipartite_path3_lemma :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧
      ∀ {α β : Type} [DecidableEq α] [DecidableEq β]
        (A : Finset α) (B : Finset β) (G : Finset (α × β)) (K : ℝ),
        G ⊆ A ×ˢ B → A.Nonempty → B.Nonempty → 1 ≤ K →
        (G.card : ℝ) ≥ (A.card : ℝ) * (B.card : ℝ) / K →
        ∃ A' ⊆ A, ∃ B' ⊆ B, A'.Nonempty ∧ B'.Nonempty ∧
          (A'.card : ℝ) ≥ c * K ^ (-C) * (A.card : ℝ) ∧
          (B'.card : ℝ) ≥ c * K ^ (-C) * (B.card : ℝ) ∧
          ∀ a' ∈ A', ∀ b' ∈ B',
            (((B ×ˢ A).filter fun p => (a', p.1) ∈ G ∧ (p.2, p.1) ∈ G ∧ (p.2, b') ∈ G).card : ℝ) ≥
              c * K ^ (-C) * (A.card : ℝ) * (B.card : ℝ) := by
  refine ⟨1 / 4096, 5, by norm_num, by norm_num, ?_⟩
  intro α β _ _ A B G K hG hA hB hK hGcard
  let A_good : Finset α :=
    A.filter fun a => (B.card : ℝ) / (2 * K) ≤ ((B.filter fun b => (a, b) ∈ G).card : ℝ)
  have hG₁_card := prune_low_degree A B G K hG hK hGcard
  obtain ⟨b₀, _, hA₁_card, hbad_le⟩ := exists_good_seed A B G K A_good hB hK hG₁_card
  let A₁ : Finset α := A_good.filter fun a => (a, b₀) ∈ G
  have hA₁_sub : A₁ ⊆ A := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hA₁_deg : ∀ a ∈ A₁, (B.card : ℝ) / (2 * K) ≤ ((B.filter fun b => (a, b) ∈ G).card : ℝ) :=
    fun a ha => (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
  exact bipartite_path3_from_seed A B G K A₁ hA hB hK hA₁_sub hA₁_deg hA₁_card hbad_le

/-- Additive Balog-Szemerédi-Gowers theorem (Theorem 2.3). -/
theorem balog_szemeredi_gowers_add :
    ∃ (c C C' : ℝ), 0 < c ∧ 0 < C ∧ 0 < C' ∧
      ∀ {α : Type} [AddCommGroup α] [DecidableEq α]
        (A B : Finset α) (G : Finset (α × α)) (K : ℝ),
        G ⊆ A ×ˢ B → A.Nonempty → B.Nonempty → 1 ≤ K →
        (G.card : ℝ) ≥ (A.card : ℝ) * (B.card : ℝ) / K →
        ∃ A' ⊆ A, ∃ B' ⊆ B, A'.Nonempty ∧ B'.Nonempty ∧
          (A'.card : ℝ) ≥ c * K ^ (-C) * (A.card : ℝ) ∧
          (B'.card : ℝ) ≥ c * K ^ (-C) * (B.card : ℝ) ∧
          ((Specs.MainStatement.sumset A' B').card : ℝ) ≤
            C' * K ^ C * ((G.image fun p => p.1 + p.2).card : ℝ) ^ 3 /
              ((A.card : ℝ) * (B.card : ℝ)) := by
  classical
  obtain ⟨c, C, hc, hC, hpath⟩ := bipartite_path3_lemma
  refine ⟨c, C, c⁻¹, hc, hC, inv_pos.mpr hc, ?_⟩
  intro α _ _ A B G K hG hA hB hK hGcard
  have hK_pos : (0 : ℝ) < K := lt_of_lt_of_le one_pos hK
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  obtain ⟨A', hA'A, B', hB'B, hA'ne, hB'ne, hA'card, hB'card, hpaths⟩ :=
    hpath A B G K hG hA hB hK hGcard
  refine ⟨A', hA'A, B', hB'B, hA'ne, hB'ne, hA'card, hB'card, ?_⟩
  let T : Finset α := Specs.MainStatement.sumset A' B'
  let S : Finset α := G.image fun p => p.1 + p.2
  have hrep : ∀ x : α, x ∈ T → ∃ p : α × α, p.1 ∈ A' ∧ p.2 ∈ B' ∧ p.1 + p.2 = x := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, hpx⟩
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    exact ⟨p, hp1, hp2, hpx⟩
  let repA : α → α := fun x => if hx : x ∈ T then (Classical.choose (hrep x hx)).1 else 0
  let repB : α → α := fun x => if hx : x ∈ T then (Classical.choose (hrep x hx)).2 else 0
  have hrepA_mem : ∀ x ∈ T, repA x ∈ A' := by
    intro x hx
    simp only [repA, dif_pos hx]
    exact (Classical.choose_spec (hrep x hx)).1
  have hrepB_mem : ∀ x ∈ T, repB x ∈ B' := by
    intro x hx
    simp only [repB, dif_pos hx]
    exact (Classical.choose_spec (hrep x hx)).2.1
  have hrep_sum : ∀ x ∈ T, repA x + repB x = x := by
    intro x hx
    simp only [repA, repB, dif_pos hx]
    exact (Classical.choose_spec (hrep x hx)).2.2
  let P : α → Finset (α × α) := fun x =>
    (B ×ˢ A).filter fun p => (repA x, p.1) ∈ G ∧ (p.2, p.1) ∈ G ∧ (p.2, repB x) ∈ G
  let dom : Finset (Σ _ : α, α × α) := T.sigma P
  let cod : Finset (α × α × α) := S ×ˢ S ×ˢ S
  let φ : (Σ _ : α, α × α) → α × α × α := fun q =>
    (repA q.1 + q.2.1, q.2.2 + q.2.1, q.2.2 + repB q.1)
  have hmaps : ∀ q ∈ dom, φ q ∈ cod := by
    rintro ⟨x, ⟨b, a⟩⟩ hq
    rcases Finset.mem_sigma.mp hq with ⟨_, hP⟩
    rcases Finset.mem_filter.mp hP with ⟨_, h1, h2, h3⟩
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_image.mpr ⟨(repA x, b), h1, rfl⟩
    · exact Finset.mem_image.mpr ⟨(a, b), h2, rfl⟩
    · exact Finset.mem_image.mpr ⟨(a, repB x), h3, rfl⟩
  have hinj : Set.InjOn φ (dom : Set (Σ _ : α, α × α)) := by
    rintro ⟨x₁, ⟨b₁, a₁⟩⟩ hq₁ ⟨x₂, ⟨b₂, a₂⟩⟩ hq₂ heq
    have hx₁ : x₁ ∈ T := (Finset.mem_sigma.mp hq₁).1
    have hx₂ : x₂ ∈ T := (Finset.mem_sigma.mp hq₂).1
    simp only [φ, Prod.mk.injEq] at heq
    rcases heq with ⟨he₁, he₂, he₃⟩
    have hx_eq : x₁ = x₂ := by
      calc x₁ = repA x₁ + repB x₁ := (hrep_sum x₁ hx₁).symm
        _ = (repA x₁ + b₁) - (a₁ + b₁) + (a₁ + repB x₁) := by abel
        _ = (repA x₂ + b₂) - (a₂ + b₂) + (a₂ + repB x₂) := by rw [he₁, he₂, he₃]
        _ = repA x₂ + repB x₂ := by abel
        _ = x₂ := hrep_sum x₂ hx₂
    subst hx_eq
    have hb_eq : b₁ = b₂ := add_left_cancel he₁
    have ha_eq : a₁ = a₂ := add_right_cancel he₃
    subst hb_eq ha_eq
    rfl
  have hdom_le_cod : (dom.card : ℝ) ≤ (S.card : ℝ) ^ 3 := by
    have hnat : dom.card ≤ cod.card := Finset.card_le_card_of_injOn φ hmaps hinj
    have hcod_card : cod.card = S.card ^ 3 := by
      simp only [cod, Finset.card_product]
      ring
    rw [hcod_card] at hnat
    exact_mod_cast hnat
  have hT_mul_le : (T.card : ℝ) * (c * K ^ (-C) * (A.card : ℝ) * (B.card : ℝ)) ≤ (dom.card : ℝ) := by
    have hsum : (T.card : ℝ) * (c * K ^ (-C) * (A.card : ℝ) * (B.card : ℝ)) ≤
        ∑ x ∈ T, ((P x).card : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun x hx => ?_
      exact hpaths (repA x) (hrepA_mem x hx) (repB x) (hrepB_mem x hx)
    have hdom_eq : (dom.card : ℝ) = ∑ x ∈ T, ((P x).card : ℝ) := by
      have : dom.card = ∑ x ∈ T, (P x).card := Finset.card_sigma (s := T) (t := P)
      exact_mod_cast this
    rwa [hdom_eq]
  have hT_le_S3 : (T.card : ℝ) * (c * K ^ (-C) * (A.card : ℝ) * (B.card : ℝ)) ≤ (S.card : ℝ) ^ 3 :=
    hT_mul_le.trans hdom_le_cod
  have hden_pos : 0 < c * K ^ (-C) * (A.card : ℝ) * (B.card : ℝ) := by
    have : 0 < K ^ (-C) := Real.rpow_pos_of_pos hK_pos (-C)
    positivity
  have hdiv : (T.card : ℝ) ≤ (S.card : ℝ) ^ 3 / (c * K ^ (-C) * (A.card : ℝ) * (B.card : ℝ)) :=
    (le_div_iff₀ hden_pos).mpr hT_le_S3
  have hrhs : (S.card : ℝ) ^ 3 / (c * K ^ (-C) * (A.card : ℝ) * (B.card : ℝ)) =
      c⁻¹ * K ^ C * (S.card : ℝ) ^ 3 / ((A.card : ℝ) * (B.card : ℝ)) := by
    have hinv : K ^ C = (K ^ (-C))⁻¹ := by
      rw [Real.rpow_neg hK_pos.le, inv_inv]
    rw [hinv, div_eq_mul_inv, div_eq_mul_inv]
    simp only [mul_inv, inv_inv]
    ring
  exact hdiv.trans_eq hrhs

/-- Multiplicative Balog-Szemerédi-Gowers theorem (Theorem 2.3). -/
theorem balog_szemeredi_gowers_mul :
    ∃ (c C C' : ℝ), 0 < c ∧ 0 < C ∧ 0 < C' ∧
      ∀ {α : Type} [CommGroup α] [DecidableEq α]
        (A B : Finset α) (G : Finset (α × α)) (K : ℝ),
        G ⊆ A ×ˢ B → A.Nonempty → B.Nonempty → 1 ≤ K →
        (G.card : ℝ) ≥ (A.card : ℝ) * (B.card : ℝ) / K →
        ∃ A' ⊆ A, ∃ B' ⊆ B, A'.Nonempty ∧ B'.Nonempty ∧
          (A'.card : ℝ) ≥ c * K ^ (-C) * (A.card : ℝ) ∧
          (B'.card : ℝ) ≥ c * K ^ (-C) * (B.card : ℝ) ∧
          ((Specs.MainStatement.prodset A' B').card : ℝ) ≤
            C' * K ^ C * ((G.image fun p => p.1 * p.2).card : ℝ) ^ 3 /
              ((A.card : ℝ) * (B.card : ℝ)) := by
  classical
  obtain ⟨c, C, C', hc, hC, hC', hadd⟩ := balog_szemeredi_gowers_add
  refine ⟨c, C, C', hc, hC, hC', ?_⟩
  intro α _ _ A B G K hG hA hB hK hGcard
  let A_add : Finset (Additive α) := A.image Additive.ofMul
  let B_add : Finset (Additive α) := B.image Additive.ofMul
  let G_add : Finset (Additive α × Additive α) := G.image (Prod.map Additive.ofMul Additive.ofMul)
  have hofMul_inj : Function.Injective (Additive.ofMul : α → Additive α) := Additive.ofMul.injective
  have htoMul_inj : Function.Injective (Additive.toMul : Additive α → α) := Additive.toMul.injective
  have hprod_inj : Function.Injective (Prod.map (Additive.ofMul : α → Additive α) Additive.ofMul) :=
    hofMul_inj.prodMap hofMul_inj
  have hA_card : A_add.card = A.card := Finset.card_image_of_injective A hofMul_inj
  have hB_card : B_add.card = B.card := Finset.card_image_of_injective B hofMul_inj
  have hG_card : G_add.card = G.card := Finset.card_image_of_injective G hprod_inj
  have hG_add_sub : G_add ⊆ A_add ×ˢ B_add := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hpG, rfl⟩
    rcases Finset.mem_product.mp (hG hpG) with ⟨hp1, hp2⟩
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hp1, Finset.mem_image_of_mem _ hp2⟩
  have hA_add_ne : A_add.Nonempty := hA.image _
  have hB_add_ne : B_add.Nonempty := hB.image _
  have hG_add_card : (G_add.card : ℝ) ≥ (A_add.card : ℝ) * (B_add.card : ℝ) / K := by
    simpa [hA_card, hB_card, hG_card] using hGcard
  obtain ⟨A'_add, hA'_add_sub, B'_add, hB'_add_sub, hA'_add_ne, hB'_add_ne,
      hA'_add_card, hB'_add_card, hsum_bound⟩ :=
    hadd A_add B_add G_add K hG_add_sub hA_add_ne hB_add_ne hK hG_add_card
  let A' : Finset α := A'_add.image Additive.toMul
  let B' : Finset α := B'_add.image Additive.toMul
  have hA'_sub : A' ⊆ A := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp (hA'_add_sub hx) with ⟨a₀, ha₀, hxa₀⟩
    rw [← hxa₀]
    exact ha₀
  have hB'_sub : B' ⊆ B := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
    rcases Finset.mem_image.mp (hB'_add_sub hy) with ⟨b₀, hb₀, hyb₀⟩
    rw [← hyb₀]
    exact hb₀
  have hA'_card : A'.card = A'_add.card := Finset.card_image_of_injective A'_add htoMul_inj
  have hB'_card : B'.card = B'_add.card := Finset.card_image_of_injective B'_add htoMul_inj
  have hprod_eq : Specs.MainStatement.prodset A' B' =
      (Specs.MainStatement.sumset A'_add B'_add).image Additive.toMul := by
    ext z
    simp only [Specs.MainStatement.prodset, Specs.MainStatement.sumset,
      Finset.mem_image, Finset.mem_product, A', B']
    constructor
    · rintro ⟨⟨a, b⟩, ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, rfl⟩
      refine ⟨x + y, ⟨(x, y), ⟨hx, hy⟩, rfl⟩, ?_⟩
      exact (toMul_add x y).symm
    · rintro ⟨w, ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩, rfl⟩
      refine ⟨(Additive.toMul x, Additive.toMul y), ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, ?_⟩
      exact (toMul_add x y).symm
  have hprod_card : (Specs.MainStatement.prodset A' B').card =
      (Specs.MainStatement.sumset A'_add B'_add).card := by
    rw [hprod_eq, Finset.card_image_of_injective _ htoMul_inj]
  have hGimg_eq : G_add.image (fun p => p.1 + p.2) =
      (G.image fun p => p.1 * p.2).image Additive.ofMul := by
    ext w
    simp only [G_add, Finset.mem_image]
    constructor
    · rintro ⟨q, ⟨p, hpG, rfl⟩, rfl⟩
      refine ⟨p.1 * p.2, ⟨p, hpG, rfl⟩, ?_⟩
      exact (ofMul_mul p.1 p.2).symm
    · rintro ⟨z, ⟨p, hpG, rfl⟩, rfl⟩
      refine ⟨(Additive.ofMul p.1, Additive.ofMul p.2), ⟨p, hpG, rfl⟩, ?_⟩
      exact (ofMul_mul p.1 p.2).symm
  have hGimg_card : (G_add.image fun p => p.1 + p.2).card =
      (G.image fun p => p.1 * p.2).card := by
    rw [hGimg_eq, Finset.card_image_of_injective _ hofMul_inj]
  refine ⟨A', hA'_sub, B', hB'_sub, hA'_add_ne.image _, hB'_add_ne.image _, ?_, ?_, ?_⟩
  · simpa [hA'_card, hA_card] using hA'_add_card
  · simpa [hB'_card, hB_card] using hB'_add_card
  · simpa [hprod_card, hGimg_card, hA_card, hB_card] using hsum_bound

end Impl.Combinatorics.BalogSzemerediGowers
