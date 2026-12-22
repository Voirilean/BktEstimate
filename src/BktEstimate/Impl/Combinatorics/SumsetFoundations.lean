import BktEstimate.Specs.MainStatement
import BktEstimate.Specs.CombinatoricsHelpers
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Combinatorics.Additive.RuzsaCovering
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Impl.Combinatorics.SumsetFoundations

open scoped BigOperators Pointwise

private lemma sumset_eq_add {α : Type*} [Add α] [DecidableEq α] (A B : Finset α) :
    Specs.MainStatement.sumset A B = A + B := by
  ext x
  simp only [Specs.MainStatement.sumset, Finset.mem_image, Finset.mem_product, Finset.mem_add]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩

private lemma prodset_eq_mul {α : Type*} [Mul α] [DecidableEq α] (A B : Finset α) :
    Specs.MainStatement.prodset A B = A * B := by
  ext x
  simp only [Specs.MainStatement.prodset, Finset.mem_image, Finset.mem_product, Finset.mem_mul]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩

private lemma sumset_neg_eq_sub {α : Type*} [AddGroup α] [DecidableEq α] (A B : Finset α) :
    Specs.MainStatement.sumset A (B.image (-·)) = A - B := by
  rw [sumset_eq_add]
  ext x
  simp only [Finset.mem_add, Finset.mem_image, Finset.mem_sub]
  constructor
  · rintro ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a, ha, b, hb, sub_eq_add_neg a b⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, -b, ⟨b, hb, rfl⟩, (sub_eq_add_neg a b).symm⟩

private lemma prodset_inv_eq_div {α : Type*} [Group α] [DecidableEq α] (A B : Finset α) :
    Specs.MainStatement.prodset A (B.image (·⁻¹)) = A / B := by
  rw [prodset_eq_mul]
  ext x
  simp only [Finset.mem_mul, Finset.mem_image, Finset.mem_div]
  constructor
  · rintro ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a, ha, b, hb, div_eq_mul_inv a b⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b⁻¹, ⟨b, hb, rfl⟩, (div_eq_mul_inv a b).symm⟩

private lemma card_sub_comm {α : Type*} [AddCommGroup α] [DecidableEq α] (B C : Finset α) :
    (B - C).card = (C - B).card := by
  have h : C - B = (B - C).image (-·) := by
    ext x
    simp only [Finset.mem_sub, Finset.mem_image]
    constructor
    · rintro ⟨c, hc, b, hb, rfl⟩
      refine ⟨b - c, ⟨b, hb, c, hc, rfl⟩, by abel⟩
    · rintro ⟨_, ⟨b, hb, c, hc, rfl⟩, rfl⟩
      exact ⟨c, hc, b, hb, by abel⟩
  rw [h, Finset.card_image_of_injective _ neg_injective]

private lemma iterSum_eq_nsmul {α : Type*} [AddCommMonoid α] [DecidableEq α]
    (B : Finset α) (m : ℕ) :
    Specs.CombinatoricsHelpers.iterSum B m = m • B := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [Specs.CombinatoricsHelpers.iterSum, sumset_eq_add, ih, succ_nsmul]

private lemma iterProd_eq_pow {α : Type*} [Monoid α] [DecidableEq α]
    (B : Finset α) (m : ℕ) :
    Specs.CombinatoricsHelpers.iterProd B m = B ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [Specs.CombinatoricsHelpers.iterProd, prodset_eq_mul, ih, pow_succ]

/-- Cauchy-Schwarz `L^2` dilation sumset lower bound (for general finite fields). -/
theorem l2_dilation_sumset_lower_bound :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (A B : Finset F),
      A.Nonempty → B.Nonempty →
      ∃ ξ : F, ξ ≠ 0 ∧
        ((A.card : ℝ) * (B.card : ℝ)) ^ 2 /
          (((A.card : ℝ) * (B.card : ℝ)) ^ 2 / ((Fintype.card F : ℝ) - 1) +
            (A.card : ℝ) * (B.card : ℝ)) ≤
          ((Specs.MainStatement.sumset A (B.image (ξ * ·))).card : ℝ) := by
  intro F _ _ _ A B hA hB
  let S : Finset F := (Finset.univ : Finset F).erase 0
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩⟩
  have hS_card : S.card = Fintype.card F - 1 :=
    Finset.card_erase_of_mem (Finset.mem_univ (0 : F))
  have hF_gt : 1 < Fintype.card F :=
    Fintype.one_lt_card_iff.mpr ⟨0, 1, zero_ne_one⟩
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  have hS_real : (S.card : ℝ) = (Fintype.card F : ℝ) - 1 := by
    rw [hS_card, Nat.cast_sub hF_gt.le, Nat.cast_one]
  let T : F → Finset F := fun ξ => Specs.MainStatement.sumset A (B.image (ξ * ·))
  let r : F → F → ℕ := fun ξ c => ((A ×ˢ B).filter fun p => p.1 + ξ * p.2 = c).card
  have hsum_r : ∀ ξ : F, ∑ c ∈ T ξ, r ξ c = A.card * B.card := by
    intro ξ
    rw [← Finset.card_product A B]
    symm
    apply Finset.card_eq_sum_card_fiberwise
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
    dsimp only [T]
    rw [sumset_eq_add]
    exact Finset.mem_add.mpr ⟨p.1, ha, ξ * p.2, Finset.mem_image_of_mem _ hb, rfl⟩
  have hcs : ∀ ξ : F,
      ((A.card : ℝ) * (B.card : ℝ)) ^ 2 ≤
        (∑ c ∈ T ξ, (r ξ c : ℝ) ^ 2) * ((T ξ).card : ℝ) := by
    intro ξ
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (T ξ) (fun c => (r ξ c : ℝ)) (fun _ => (1 : ℝ))
    have hsum_cast : (∑ c ∈ T ξ, (r ξ c : ℝ)) = (A.card : ℝ) * (B.card : ℝ) := by
      exact_mod_cast hsum_r ξ
    simpa [hsum_cast] using h1
  have hE_eq : ∀ ξ : F,
      ∑ c ∈ T ξ, r ξ c ^ 2 =
        (((A ×ˢ B) ×ˢ (A ×ˢ B)).filter fun q =>
          q.1.1 + ξ * q.1.2 = q.2.1 + ξ * q.2.2).card := by
    intro ξ
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := ((A ×ˢ B) ×ˢ (A ×ˢ B)).filter fun q => q.1.1 + ξ * q.1.2 = q.2.1 + ξ * q.2.2)
      (t := T ξ)
      (f := fun q => q.1.1 + ξ * q.1.2)
      (fun q hq => by
        rcases Finset.mem_filter.mp hq with ⟨hqmem, _⟩
        rcases Finset.mem_product.mp hqmem with ⟨hp1, _⟩
        rcases Finset.mem_product.mp hp1 with ⟨ha, hb⟩
        dsimp only [T]
        rw [sumset_eq_add]
        exact Finset.mem_add.mpr ⟨q.1.1, ha, ξ * q.1.2, Finset.mem_image_of_mem _ hb, rfl⟩)
    rw [hfib]
    refine Finset.sum_congr rfl fun c _hc => ?_
    rw [Finset.filter_filter]
    have hset :
        (((A ×ˢ B) ×ˢ (A ×ˢ B)).filter fun q =>
          (q.1.1 + ξ * q.1.2 = q.2.1 + ξ * q.2.2) ∧ q.1.1 + ξ * q.1.2 = c) =
        ((A ×ˢ B).filter fun p => p.1 + ξ * p.2 = c) ×ˢ
          ((A ×ˢ B).filter fun p => p.1 + ξ * p.2 = c) := by
      ext ⟨p₁, p₂⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨fun ⟨h, heq, hc⟩ => ⟨⟨h.1, hc⟩, ⟨h.2, heq.symm.trans hc⟩⟩,
             fun ⟨⟨hp1, hc1⟩, ⟨hp2, hc2⟩⟩ => ⟨⟨hp1, hp2⟩, hc1.trans hc2.symm, hc1⟩⟩
    rw [hset, Finset.card_product, sq]
  have hsum_E :
      ∑ ξ ∈ S, ∑ c ∈ T ξ, r ξ c ^ 2 ≤
        (A.card * B.card) ^ 2 + A.card * B.card * S.card := by
    calc ∑ ξ ∈ S, ∑ c ∈ T ξ, r ξ c ^ 2
        = ∑ ξ ∈ S, (((A ×ˢ B) ×ˢ (A ×ˢ B)).filter fun q =>
            q.1.1 + ξ * q.1.2 = q.2.1 + ξ * q.2.2).card := by
          refine Finset.sum_congr rfl fun ξ _ => hE_eq ξ
      _ = ∑ ξ ∈ S, ∑ q ∈ (A ×ˢ B) ×ˢ (A ×ˢ B),
            if q.1.1 + ξ * q.1.2 = q.2.1 + ξ * q.2.2 then 1 else 0 := by
          refine Finset.sum_congr rfl fun ξ _ => ?_
          rw [Finset.card_filter]
      _ = ∑ q ∈ (A ×ˢ B) ×ˢ (A ×ˢ B),
            (S.filter fun ξ => q.1.1 + ξ * q.1.2 = q.2.1 + ξ * q.2.2).card := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.card_filter]
      _ ≤ ∑ q ∈ (A ×ˢ B) ×ˢ (A ×ˢ B), (1 + if q.1 = q.2 then S.card else 0) := by
          refine Finset.sum_le_sum fun q _hq => ?_
          by_cases hqq : q.1 = q.2
          · simp only [hqq, ↓reduceIte]
            exact (Finset.card_filter_le _ _).trans (Nat.le_add_left _ _)
          · simp only [hqq, ↓reduceIte, add_zero]
            refine Finset.card_le_one.mpr ?_
            intro ξ₁ hξ₁ ξ₂ hξ₂
            have e₁ := (Finset.mem_filter.mp hξ₁).2
            have e₂ := (Finset.mem_filter.mp hξ₂).2
            have hdiff : (ξ₁ - ξ₂) * (q.1.2 - q.2.2) = 0 := by
              linear_combination e₁ - e₂
            rcases mul_eq_zero.mp hdiff with hξ | hb
            · exact sub_eq_zero.mp hξ
            · exfalso
              have hb' : q.1.2 = q.2.2 := sub_eq_zero.mp hb
              have ha' : q.1.1 = q.2.1 := by
                have hmul : ξ₁ * q.1.2 = ξ₁ * q.2.2 := congrArg (ξ₁ * ·) hb'
                linear_combination e₁ - hmul
              exact hqq (Prod.ext ha' hb')
      _ = (A.card * B.card) ^ 2 + A.card * B.card * S.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
            Finset.card_product, Finset.card_product, ← sq]
          have hdiag :
              ∑ q ∈ (A ×ˢ B) ×ˢ (A ×ˢ B), (if q.1 = q.2 then S.card else 0) =
                A.card * B.card * S.card := by
            rw [Finset.sum_product]
            have hinner : ∀ x ∈ A ×ˢ B,
                (∑ y ∈ A ×ˢ B, if x = y then S.card else 0) = S.card := by
              intro x hx
              have : (∑ y ∈ A ×ˢ B, if x = y then S.card else 0) =
                  ∑ y ∈ A ×ˢ B, if y = x then S.card else 0 :=
                Finset.sum_congr rfl fun y _ => by simp only [eq_comm]
              rw [this, Finset.sum_ite_eq', if_pos hx]
            rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_product, smul_eq_mul]
          rw [hdiag]
  obtain ⟨ξ, hξS, hξmin⟩ :=
    Finset.exists_min_image S (fun ξ => ∑ c ∈ T ξ, (r ξ c : ℝ) ^ 2) hS_ne
  have hξ_ne : ξ ≠ 0 := (Finset.mem_erase.mp hξS).1
  have havg :
      (S.card : ℝ) * (∑ c ∈ T ξ, (r ξ c : ℝ) ^ 2) ≤
        ((A.card : ℝ) * (B.card : ℝ)) ^ 2 + (A.card : ℝ) * (B.card : ℝ) * (S.card : ℝ) := by
    have h1 : (S.card : ℝ) * (∑ c ∈ T ξ, (r ξ c : ℝ) ^ 2) ≤
        ∑ ξ' ∈ S, ∑ c ∈ T ξ', (r ξ' c : ℝ) ^ 2 := by
      have := Finset.card_nsmul_le_sum S (fun ξ' => ∑ c ∈ T ξ', (r ξ' c : ℝ) ^ 2)
        (∑ c ∈ T ξ, (r ξ c : ℝ) ^ 2) (fun ξ' hξ' => hξmin ξ' hξ')
      simpa [nsmul_eq_mul] using this
    have h2 : ∑ ξ' ∈ S, ∑ c ∈ T ξ', (r ξ' c : ℝ) ^ 2 ≤
        ((A.card : ℝ) * (B.card : ℝ)) ^ 2 + (A.card : ℝ) * (B.card : ℝ) * (S.card : ℝ) := by
      exact_mod_cast hsum_E
    exact h1.trans h2
  have hE_bound :
      ∑ c ∈ T ξ, (r ξ c : ℝ) ^ 2 ≤
        ((A.card : ℝ) * (B.card : ℝ)) ^ 2 / ((Fintype.card F : ℝ) - 1) +
          (A.card : ℝ) * (B.card : ℝ) := by
    rw [← hS_real]
    have hdiv : ∑ c ∈ T ξ, (r ξ c : ℝ) ^ 2 ≤
        (((A.card : ℝ) * (B.card : ℝ)) ^ 2 + (A.card : ℝ) * (B.card : ℝ) * (S.card : ℝ)) /
          (S.card : ℝ) :=
      (le_div_iff₀ hS_pos).mpr (by simpa [mul_comm] using havg)
    refine hdiv.trans_eq ?_
    rw [add_div, mul_div_cancel_right₀ _ hS_pos.ne']
  have hE_pos : 0 < ∑ c ∈ T ξ, (r ξ c : ℝ) ^ 2 := by
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    have hmem : a + ξ * b ∈ T ξ := by
      dsimp only [T]
      rw [sumset_eq_add]
      exact Finset.mem_add.mpr ⟨a, ha, ξ * b, Finset.mem_image_of_mem _ hb, rfl⟩
    have hr_pos : 0 < r ξ (a + ξ * b) :=
      Finset.card_pos.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩⟩
    have hterm_pos : (0 : ℝ) < (r ξ (a + ξ * b) : ℝ) ^ 2 :=
      sq_pos_of_pos (Nat.cast_pos.mpr hr_pos)
    exact lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (fun c _ => sq_nonneg (r ξ c : ℝ)) hmem)
  refine ⟨ξ, hξ_ne, ?_⟩
  have hcs_ξ := hcs ξ
  have hdiv1 : ((A.card : ℝ) * (B.card : ℝ)) ^ 2 / (∑ c ∈ T ξ, (r ξ c : ℝ) ^ 2) ≤
      ((T ξ).card : ℝ) :=
    (div_le_iff₀ hE_pos).mpr (by simpa [mul_comm] using hcs_ξ)
  have hdiv2 : ((A.card : ℝ) * (B.card : ℝ)) ^ 2 /
        (((A.card : ℝ) * (B.card : ℝ)) ^ 2 / ((Fintype.card F : ℝ) - 1) +
          (A.card : ℝ) * (B.card : ℝ)) ≤
      ((A.card : ℝ) * (B.card : ℝ)) ^ 2 / (∑ c ∈ T ξ, (r ξ c : ℝ) ^ 2) :=
    div_le_div_of_nonneg_left (sq_nonneg _) hE_pos hE_bound
  exact hdiv2.trans hdiv1

/-- Lemma 2.1 (Dilation sumset lower bound in finite fields). -/
theorem dilation_sumset_lower_bound :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (A B : Finset F),
      A.Nonempty → B.Nonempty →
      ∃ ξ : F, ξ ≠ 0 ∧
        min ((A.card : ℝ) * (B.card : ℝ) / 2) ((Fintype.card F : ℝ) / 10) ≤
          ((Specs.MainStatement.sumset A (B.image (ξ * ·))).card : ℝ) := by
  intro F _ _ _ A B hA hB
  obtain ⟨ξ, hξ_ne, hl2⟩ := l2_dilation_sumset_lower_bound A B hA hB
  refine ⟨ξ, hξ_ne, ?_⟩
  refine le_trans ?_ hl2
  set x : ℝ := (A.card : ℝ) * (B.card : ℝ)
  set q : ℝ := (Fintype.card F : ℝ)
  have hx : 1 ≤ x := by
    have hx_nat : 1 ≤ A.card * B.card := Nat.mul_pos hA.card_pos hB.card_pos
    show (1 : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ)
    exact_mod_cast hx_nat
  have hq : 2 ≤ q := by
    have hF2 : 2 ≤ Fintype.card F := Fintype.one_lt_card_iff.mpr ⟨0, 1, zero_ne_one⟩
    show (2 : ℝ) ≤ (Fintype.card F : ℝ)
    exact_mod_cast hF2
  have hq1 : 0 < q - 1 := by linarith
  have hden_pos : 0 < x ^ 2 / (q - 1) + x := by positivity
  by_cases hxq : x ≤ q - 1
  · refine min_le_of_left_le ?_
    rw [le_div_iff₀ hden_pos]
    have h1 : x ^ 2 / (q - 1) ≤ x := by
      rw [div_le_iff₀ hq1]
      nlinarith
    nlinarith
  · push_neg at hxq
    refine min_le_of_right_le ?_
    rw [le_div_iff₀ hden_pos]
    have h1 : x < x ^ 2 / (q - 1) := by
      rw [lt_div_iff₀ hq1]
      nlinarith
    have h2 : q / 10 * (x ^ 2 / (q - 1) + x) ≤ q / 10 * (2 * (x ^ 2 / (q - 1))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : q / 10 * (2 * (x ^ 2 / (q - 1))) = (q / (5 * (q - 1))) * x ^ 2 := by
      field_simp [hq1.ne']
      ring
    have h4 : q / (5 * (q - 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have h5 : (q / (5 * (q - 1))) * x ^ 2 ≤ 1 * x ^ 2 := by
      gcongr
    linarith

/-- Ruzsa triangle inequality in finite abelian groups. -/
theorem ruzsa_triangle_ineq :
    ∀ {α : Type} [AddCommGroup α] [DecidableEq α] (A B C : Finset α),
      B.Nonempty →
      (B.card : ℝ) * ((Specs.MainStatement.sumset A (C.image (-·))).card : ℝ) ≤
        ((Specs.MainStatement.sumset A (B.image (-·))).card : ℝ) *
          ((Specs.MainStatement.sumset B (C.image (-·))).card : ℝ) := by
  intro α _ _ A B C _hB
  rw [sumset_neg_eq_sub, sumset_neg_eq_sub, sumset_neg_eq_sub]
  have h := Finset.ruzsa_triangle_inequality_sub_sub_sub A B C
  rw [card_sub_comm C B] at h
  have h' : B.card * (A - C).card ≤ (A - B).card * (B - C).card := by
    simpa [mul_comm] using h
  exact_mod_cast h'

/-- Ruzsa covering lemma (Lemma 3.2). -/
theorem ruzsa_covering :
    ∀ {α : Type} [AddCommGroup α] [DecidableEq α] (A B : Finset α) (K : ℝ),
      A.Nonempty →
      ((Specs.MainStatement.sumset A B).card : ℝ) ≤ K * (A.card : ℝ) →
      ∃ X ⊆ B, (X.card : ℝ) ≤ K ∧
        ∀ b ∈ B, ∃ x ∈ X, ∃ a₁ ∈ A, ∃ a₂ ∈ A, b + a₁ = x + a₂ := by
  intro α _ _ A B K hA hK
  rw [sumset_eq_add, add_comm] at hK
  obtain ⟨X, hXB, hXK, hcov⟩ := Finset.ruzsa_covering_add hA hK
  refine ⟨X, hXB, hXK, ?_⟩
  intro b hb
  have hmem := hcov hb
  rcases Finset.mem_add.mp hmem with ⟨x, hx, d, hd, hxd⟩
  rcases Finset.mem_sub.mp hd with ⟨a₂, ha₂, a₁, ha₁, haeq⟩
  refine ⟨x, hx, a₁, ha₁, a₂, ha₂, ?_⟩
  rw [← hxd, ← haeq]
  abel

/-- Additive Plünnecke-Ruzsa inequality (Lemma 2.2). -/
theorem plunnecke_ruzsa_add :
    ∀ {α : Type} [AddCommGroup α] [DecidableEq α] (A B : Finset α) (K : ℝ),
      A.Nonempty → B.Nonempty →
      ((Specs.MainStatement.sumset A B).card : ℝ) ≤ K * (A.card : ℝ) →
      ∀ m n : ℕ,
        ((Specs.MainStatement.sumset
          (Specs.CombinatoricsHelpers.iterSum B m)
          ((Specs.CombinatoricsHelpers.iterSum B n).image (-·))).card : ℝ) ≤
          K ^ (m + n) * (A.card : ℝ) := by
  intro α _ _ A B K hA _hB hK m n
  rw [sumset_neg_eq_sub, iterSum_eq_nsmul, iterSum_eq_nsmul]
  rw [sumset_eq_add] at hK
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hdiv : ((A + B).card : ℝ) / (A.card : ℝ) ≤ K := (div_le_iff₀ hApos).mpr hK
  have hpow : (((A + B).card : ℝ) / (A.card : ℝ)) ^ (m + n) ≤ K ^ (m + n) :=
    pow_le_pow_left₀ (by positivity) hdiv (m + n)
  have hpr_q := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hA B m n
  have hpr : ((m • B - n • B).card : ℝ) ≤
      (((A + B).card : ℝ) / (A.card : ℝ)) ^ (m + n) * (A.card : ℝ) := by
    have hc := NNRat.cast_le (K := ℝ).mpr hpr_q
    push_cast at hc
    exact hc
  exact hpr.trans (mul_le_mul_of_nonneg_right hpow hApos.le)

/-- Multiplicative Plünnecke-Ruzsa inequality (Lemma 2.2). -/
theorem plunnecke_ruzsa_mul :
    ∀ {α : Type} [CommGroup α] [DecidableEq α] (A B : Finset α) (K : ℝ),
      A.Nonempty → B.Nonempty →
      ((Specs.MainStatement.prodset A B).card : ℝ) ≤ K * (A.card : ℝ) →
      ∀ m n : ℕ,
        ((Specs.MainStatement.prodset
          (Specs.CombinatoricsHelpers.iterProd B m)
          ((Specs.CombinatoricsHelpers.iterProd B n).image (·⁻¹))).card : ℝ) ≤
          K ^ (m + n) * (A.card : ℝ) := by
  intro α _ _ A B K hA _hB hK m n
  rw [prodset_inv_eq_div, iterProd_eq_pow, iterProd_eq_pow]
  rw [prodset_eq_mul] at hK
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hdiv : ((A * B).card : ℝ) / (A.card : ℝ) ≤ K := (div_le_iff₀ hApos).mpr hK
  have hpow : (((A * B).card : ℝ) / (A.card : ℝ)) ^ (m + n) ≤ K ^ (m + n) :=
    pow_le_pow_left₀ (by positivity) hdiv (m + n)
  have hpr_q := Finset.pluennecke_ruzsa_inequality_pow_div_pow_mul hA B m n
  have hpr : ((B ^ m / B ^ n).card : ℝ) ≤
      (((A * B).card : ℝ) / (A.card : ℝ)) ^ (m + n) * (A.card : ℝ) := by
    have hc := NNRat.cast_le (K := ℝ).mpr hpr_q
    push_cast at hc
    exact hc
  exact hpr.trans (mul_le_mul_of_nonneg_right hpow hApos.le)

private def cross3 {F : Type*} [Ring F] (a b : Fin 3 → F) : Fin 3 → F
  | ⟨0, _⟩ => a 1 * b 2 - a 2 * b 1
  | ⟨1, _⟩ => a 2 * b 0 - a 0 * b 2
  | ⟨2, _⟩ => a 0 * b 1 - a 1 * b 0

private lemma cross3_zero_proportional {F : Type*} [Field F] {a b : Fin 3 → F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : cross3 a b = 0) :
    ∃ c : Fˣ, a = (c : F) • b := by
  have h0 : a 1 * b 2 - a 2 * b 1 = 0 := congrFun hc 0
  have h1 : a 2 * b 0 - a 0 * b 2 = 0 := congrFun hc 1
  have h2 : a 0 * b 1 - a 1 * b 0 = 0 := congrFun hc 2
  have hminor : ∀ i j : Fin 3, a i * b j = a j * b i := by
    intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact sub_eq_zero.mp h2
    · exact (sub_eq_zero.mp h1).symm
    · exact (sub_eq_zero.mp h2).symm
    · rfl
    · exact sub_eq_zero.mp h0
    · exact sub_eq_zero.mp h1
    · exact (sub_eq_zero.mp h0).symm
    · rfl
  obtain ⟨j, hbj⟩ : ∃ j : Fin 3, b j ≠ 0 := Function.ne_iff.mp hb
  let k : F := a j / b j
  have hmul : ∀ i : Fin 3, a i = k * b i := by
    intro i
    have hm := hminor i j
    have hdiff : (a i - k * b i) * b j = 0 := by
      dsimp only [k]
      field_simp [hbj]
      linear_combination hm
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hbj)
  have hk : k ≠ 0 := by
    intro hk0
    apply ha
    ext i
    rw [hmul i, hk0, zero_mul, Pi.zero_apply]
  refine ⟨Units.mk0 k hk, ?_⟩
  ext i
  exact hmul i

private lemma dot3_zero_cross3 {F : Type*} [Field F] {a b u : Fin 3 → F}
    (hau : (∑ i : Fin 3, u i * a i) = 0)
    (hbu : (∑ i : Fin 3, u i * b i) = 0) :
    cross3 u (cross3 a b) = 0 := by
  rw [Fin.sum_univ_three] at hau hbu
  ext i
  fin_cases i
  · change u 1 * (a 0 * b 1 - a 1 * b 0) - u 2 * (a 2 * b 0 - a 0 * b 2) = 0
    linear_combination a 0 * hbu - b 0 * hau
  · change u 2 * (a 1 * b 2 - a 2 * b 1) - u 0 * (a 0 * b 1 - a 1 * b 0) = 0
    linear_combination a 1 * hbu - b 1 * hau
  · change u 0 * (a 2 * b 0 - a 0 * b 2) - u 1 * (a 1 * b 2 - a 2 * b 1) = 0
    linear_combination a 2 * hbu - b 2 * hau

private lemma projIncident_unique_point {F : Type*} [Field F]
    {l₁ l₂ : Specs.MainStatement.ProjLine F} (hl : l₁ ≠ l₂)
    {p₁ p₂ : Specs.MainStatement.ProjPoint F}
    (h₁₁ : Specs.MainStatement.projIncident p₁ l₁)
    (h₁₂ : Specs.MainStatement.projIncident p₁ l₂)
    (h₂₁ : Specs.MainStatement.projIncident p₂ l₁)
    (h₂₂ : Specs.MainStatement.projIncident p₂ l₂) :
    p₁ = p₂ := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep (s := Specs.MainStatement.dilationSetoid F) l₁
  obtain ⟨b, rfl⟩ := Quotient.exists_rep (s := Specs.MainStatement.dilationSetoid F) l₂
  obtain ⟨u, rfl⟩ := Quotient.exists_rep (s := Specs.MainStatement.dilationSetoid F) p₁
  obtain ⟨v, rfl⟩ := Quotient.exists_rep (s := Specs.MainStatement.dilationSetoid F) p₂
  simp only [Specs.MainStatement.projIncident, Quotient.lift₂_mk] at h₁₁ h₁₂ h₂₁ h₂₂
  have hw : cross3 a.1 b.1 ≠ 0 := by
    intro hzero
    obtain ⟨c, hc⟩ := cross3_zero_proportional a.2 b.2 hzero
    apply hl
    exact Quotient.sound ⟨c, hc⟩
  obtain ⟨c₁, hc₁⟩ := cross3_zero_proportional u.2 hw (dot3_zero_cross3 h₁₁ h₁₂)
  obtain ⟨c₂, hc₂⟩ := cross3_zero_proportional v.2 hw (dot3_zero_cross3 h₂₁ h₂₂)
  apply Quotient.sound
  refine ⟨c₁ * c₂⁻¹, ?_⟩
  ext i
  have h1 := congrFun hc₁ i
  have h2 := congrFun hc₂ i
  simp only [Pi.smul_apply, smul_eq_mul, Units.val_mul, Units.val_inv_eq_inv_val] at h1 h2 ⊢
  rw [h1, h2]
  field_simp [c₂.ne_zero]
  ring

private lemma projIncident_symm {F : Type*} [Field F]
    (p : Specs.MainStatement.ProjPoint F) (l : Specs.MainStatement.ProjLine F) :
    Specs.MainStatement.projIncident p l ↔
      Specs.MainStatement.projIncident
        (l : Quotient (Specs.MainStatement.dilationSetoid F))
        (p : Quotient (Specs.MainStatement.dilationSetoid F)) := by
  obtain ⟨u, rfl⟩ := Quotient.exists_rep (s := Specs.MainStatement.dilationSetoid F) p
  obtain ⟨v, rfl⟩ := Quotient.exists_rep (s := Specs.MainStatement.dilationSetoid F) l
  simp only [Specs.MainStatement.projIncident, Quotient.lift₂_mk]
  have h : (∑ i : Fin 3, u.1 i * v.1 i) = ∑ i : Fin 3, v.1 i * u.1 i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h]

private lemma projIncidences_symm {F : Type*} [Field F]
    (P : Finset (Specs.MainStatement.ProjPoint F))
    (L : Finset (Specs.MainStatement.ProjLine F)) :
    Specs.MainStatement.projIncidences P L =
      Specs.MainStatement.projIncidences
        (L : Finset (Specs.MainStatement.ProjPoint F))
        (P : Finset (Specs.MainStatement.ProjLine F)) := by
  classical
  simp only [Specs.MainStatement.projIncidences]
  refine Finset.card_bij (fun pl _ => (pl.2, pl.1)) ?_ ?_ ?_
  · intro ⟨p, l⟩ hmem
    simp only [Finset.mem_filter, Finset.mem_product] at hmem ⊢
    exact ⟨⟨hmem.1.2, hmem.1.1⟩, (projIncident_symm p l).mp hmem.2⟩
  · intro ⟨p₁, l₁⟩ _ ⟨p₂, l₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  · intro ⟨l, p⟩ hmem
    simp only [Finset.mem_filter, Finset.mem_product] at hmem
    exact ⟨(p, l), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem.1.2, hmem.1.1⟩,
      (projIncident_symm p l).mpr hmem.2⟩, rfl⟩

/-- Projective point-line incidence Cauchy-Schwarz bound (left form, Corollary 5.2). -/
theorem projIncidences_cauchy_schwarz_left :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F]
      (P : Finset (Specs.MainStatement.ProjPoint F))
      (L : Finset (Specs.MainStatement.ProjLine F)),
      (Specs.MainStatement.projIncidences P L : ℝ) ≤
        (P.card : ℝ) ^ ((1 : ℝ) / 2) * (L.card : ℝ) + (P.card : ℝ) := by
  intro F _ _ _ P L
  classical
  let deg : Specs.MainStatement.ProjPoint F → ℕ :=
    fun p => (L.filter fun l => Specs.MainStatement.projIncident p l).card
  have hI_eq : Specs.MainStatement.projIncidences P L = ∑ p ∈ P, deg p := by
    simp only [Specs.MainStatement.projIncidences, deg, Finset.card_filter, Finset.sum_product]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq P (fun p => (deg p : ℝ)) (fun _ => (1 : ℝ))
  have hcs' : (Specs.MainStatement.projIncidences P L : ℝ) ^ 2 ≤
      (∑ p ∈ P, (deg p : ℝ) ^ 2) * (P.card : ℝ) := by
    have hsum_cast : (∑ p ∈ P, (deg p : ℝ)) = (Specs.MainStatement.projIncidences P L : ℝ) := by
      exact_mod_cast hI_eq.symm
    simpa [hsum_cast] using hcs
  have hdeg_sq : ∑ p ∈ P, deg p ^ 2 ≤
      Specs.MainStatement.projIncidences P L + L.card ^ 2 := by
    calc ∑ p ∈ P, deg p ^ 2
        = ∑ p ∈ P, ((L ×ˢ L).filter fun ll =>
            Specs.MainStatement.projIncident p ll.1 ∧
              Specs.MainStatement.projIncident p ll.2).card := by
          refine Finset.sum_congr rfl fun p _ => ?_
          dsimp only [deg]
          rw [sq, ← Finset.card_product]
          congr 1
          ext ⟨l₁, l₂⟩
          simp only [Finset.mem_filter, Finset.mem_product]
          tauto
      _ = ∑ p ∈ P, ∑ ll ∈ L ×ˢ L,
            if Specs.MainStatement.projIncident p ll.1 ∧
                Specs.MainStatement.projIncident p ll.2 then 1 else 0 := by
          refine Finset.sum_congr rfl fun p _ => Finset.card_filter _ _
      _ = ∑ ll ∈ L ×ˢ L, (P.filter fun p =>
            Specs.MainStatement.projIncident p ll.1 ∧
              Specs.MainStatement.projIncident p ll.2).card := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ll _ => (Finset.card_filter _ _).symm
      _ ≤ ∑ ll ∈ L ×ˢ L,
            ((if ll.1 = ll.2 then (P.filter fun p => Specs.MainStatement.projIncident p ll.1).card else 0) + 1) := by
          refine Finset.sum_le_sum fun ll _ => ?_
          by_cases hll : ll.1 = ll.2
          · simp only [hll, ↓reduceIte]
            have heq : (P.filter fun p => Specs.MainStatement.projIncident p ll.2 ∧
                Specs.MainStatement.projIncident p ll.2) =
                P.filter fun p => Specs.MainStatement.projIncident p ll.2 := by
              ext p; simp only [Finset.mem_filter, and_self]
            rw [heq]
            exact Nat.le_add_right _ _
          · simp only [hll, ↓reduceIte, zero_add]
            refine Finset.card_le_one.mpr ?_
            intro p₁ hp₁ p₂ hp₂
            rcases Finset.mem_filter.mp hp₁ with ⟨_, h₁₁, h₁₂⟩
            rcases Finset.mem_filter.mp hp₂ with ⟨_, h₂₁, h₂₂⟩
            exact projIncident_unique_point hll h₁₁ h₁₂ h₂₁ h₂₂
      _ = Specs.MainStatement.projIncidences P L + L.card ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_product, smul_eq_mul, mul_one, ← sq]
          congr 1
          rw [Finset.sum_product]
          have hdiag : ∀ l₁ ∈ L,
              (∑ l₂ ∈ L, if l₁ = l₂ then
                (P.filter fun p => Specs.MainStatement.projIncident p l₁).card else 0) =
                (P.filter fun p => Specs.MainStatement.projIncident p l₁).card := by
            intro l₁ hl₁
            have : (∑ l₂ ∈ L, if l₁ = l₂ then
                (P.filter fun p => Specs.MainStatement.projIncident p l₁).card else 0) =
                ∑ l₂ ∈ L, if l₂ = l₁ then
                (P.filter fun p => Specs.MainStatement.projIncident p l₁).card else 0 :=
              Finset.sum_congr rfl fun l₂ _ => by simp only [eq_comm]
            rw [this, Finset.sum_ite_eq', if_pos hl₁]
          rw [Finset.sum_congr rfl hdiag]
          simp only [Specs.MainStatement.projIncidences, Finset.card_filter, Finset.sum_product_right]
  have hdeg_sq_real : ∑ p ∈ P, (deg p : ℝ) ^ 2 ≤
      (Specs.MainStatement.projIncidences P L : ℝ) + (L.card : ℝ) ^ 2 := by
    exact_mod_cast hdeg_sq
  set I : ℝ := (Specs.MainStatement.projIncidences P L : ℝ)
  set p : ℝ := (P.card : ℝ)
  set l : ℝ := (L.card : ℝ)
  have hI_cs : I ^ 2 ≤ p * I + p * l ^ 2 := by
    calc I ^ 2 ≤ (∑ x ∈ P, (deg x : ℝ) ^ 2) * p := hcs'
      _ ≤ (I + l ^ 2) * p := mul_le_mul_of_nonneg_right hdeg_sq_real (by positivity)
      _ = p * I + p * l ^ 2 := by ring
  by_cases hIp : I ≤ p
  · have hnonneg : 0 ≤ p ^ ((1 : ℝ) / 2) * l := by positivity
    linarith
  · push_neg at hIp
    have hp_nonneg : 0 ≤ p := by positivity
    have hl_nonneg : 0 ≤ l := by positivity
    have hsq : (I - p) ^ 2 ≤ (p ^ ((1 : ℝ) / 2) * l) ^ 2 := by
      have hp_rpow : (p ^ ((1 : ℝ) / 2)) ^ 2 = p := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp_nonneg]
        norm_num
      have hmul : (p ^ ((1 : ℝ) / 2) * l) ^ 2 = p * l ^ 2 := by
        rw [mul_pow, hp_rpow]
      rw [hmul]
      nlinarith
    have hle : I - p ≤ p ^ ((1 : ℝ) / 2) * l := by
      have habs := abs_le_of_sq_le_sq' hsq (by positivity)
      exact habs.2
    linarith

/-- Projective point-line incidence Cauchy-Schwarz bound (right form, Corollary 5.2). -/
theorem projIncidences_cauchy_schwarz_right :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F]
      (P : Finset (Specs.MainStatement.ProjPoint F))
      (L : Finset (Specs.MainStatement.ProjLine F)),
      (Specs.MainStatement.projIncidences P L : ℝ) ≤
        (L.card : ℝ) ^ ((1 : ℝ) / 2) * (P.card : ℝ) + (L.card : ℝ) := by
  intro F _ _ _ P L
  rw [projIncidences_symm]
  exact projIncidences_cauchy_schwarz_left
    (L : Finset (Specs.MainStatement.ProjPoint F))
    (P : Finset (Specs.MainStatement.ProjLine F))

end Impl.Combinatorics.SumsetFoundations
