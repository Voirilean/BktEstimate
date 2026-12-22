import BktEstimate.Specs.MainStatement
import BktEstimate.Specs.CombinatoricsHelpers
import BktEstimate.Impl.Combinatorics.SumsetFoundations
import BktEstimate.Impl.Combinatorics.BalogSzemerediGowers
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Combinatorics.Additive.RuzsaCovering
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Impl.SumProduct.PolynomialEstimate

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

private lemma card_add_le_mul {α : Type*} [Add α] [DecidableEq α] (A B : Finset α) :
    (A + B).card ≤ A.card * B.card := by
  rw [← sumset_eq_add]
  exact Finset.card_image_le.trans (by rw [Finset.card_product])

private lemma card_mul_le_mul {α : Type*} [Mul α] [DecidableEq α] (A B : Finset α) :
    (A * B).card ≤ A.card * B.card := by
  rw [← prodset_eq_mul]
  exact Finset.card_image_le.trans (by rw [Finset.card_product])

/-! ## Part 1: Iterated Polynomial Estimate (Lemma 3.1) -/

private def EssContained {F : Type*} [Add F] [DecidableEq F]
    (B C : Finset F) (M : ℝ) : Prop :=
  ∃ X : Finset F, (X.card : ℝ) ≤ M ∧ B ⊆ X + C

private def Good {F : Type*} [Field F] [DecidableEq F]
    (A : Finset F) (x : F) (M : ℝ) : Prop :=
  EssContained (A.image (x * ·)) (A - A) M

private lemma essContained_mono {F : Type*} [Add F] [DecidableEq F]
    {B₁ B₂ C : Finset F} {M₁ M₂ : ℝ}
    (hsub : B₁ ⊆ B₂) (hM : M₁ ≤ M₂) (h : EssContained B₂ C M₁) :
    EssContained B₁ C M₂ := by
  rcases h with ⟨X, hX, hB⟩
  exact ⟨X, hX.trans hM, hsub.trans hB⟩

private lemma essContained_add_self {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (A : Finset F) (K : ℝ) (h1 : (1 : F) ∈ A)
    (hAA : ((Specs.MainStatement.sumset
      (Specs.MainStatement.prodset A A)
      ((Specs.MainStatement.prodset A A).image (-·))).card : ℝ) ≤ K * (A.card : ℝ)) :
    EssContained ((A - A) + (A - A)) (A - A) (K ^ 5) := by
  have hA_ne : A.Nonempty := ⟨1, h1⟩
  have hnegA_ne : (A.image (-·)).Nonempty := ⟨-1, Finset.mem_image_of_mem _ h1⟩
  have hsub_sub : Specs.MainStatement.sumset A (A.image (-·)) ⊆
      Specs.MainStatement.sumset
        (Specs.MainStatement.prodset A A)
        ((Specs.MainStatement.prodset A A).image (-·)) := by
    rw [sumset_neg_eq_sub, sumset_neg_eq_sub, prodset_eq_mul]
    intro x hx
    rcases Finset.mem_sub.mp hx with ⟨a, ha, b, hb, rfl⟩
    refine Finset.mem_sub.mpr ⟨a * 1, Finset.mem_mul.mpr ⟨a, ha, 1, h1, rfl⟩,
      b * 1, Finset.mem_mul.mpr ⟨b, hb, 1, h1, rfl⟩, by simp⟩
  have hAsub_le : ((Specs.MainStatement.sumset A (A.image (-·))).card : ℝ) ≤ K * (A.card : ℝ) := by
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub_sub)).trans hAA
  have hPR :=
    Impl.Combinatorics.SumsetFoundations.plunnecke_ruzsa_add
      A (A.image (-·)) K hA_ne hnegA_ne hAsub_le 2 3
  have hiter_sub : A + ((A - A) + (A - A)) ⊆
      Specs.MainStatement.sumset
        (Specs.CombinatoricsHelpers.iterSum (A.image (-·)) 2)
        ((Specs.CombinatoricsHelpers.iterSum (A.image (-·)) 3).image (-·)) := by
    rw [sumset_neg_eq_sub]
    intro x hx
    rcases Finset.mem_add.mp hx with ⟨a₀, ha₀, y, hy, rfl⟩
    rcases Finset.mem_add.mp hy with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
    rcases Finset.mem_sub.mp hd₁ with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
    rcases Finset.mem_sub.mp hd₂ with ⟨a₂, ha₂, b₂, hb₂, rfl⟩
    refine Finset.mem_sub.mpr ⟨0 + -b₁ + -b₂, ?_, 0 + -a₀ + -a₁ + -a₂, ?_, by abel⟩
    · simp only [Specs.CombinatoricsHelpers.iterSum, sumset_eq_add]
      refine Finset.mem_add.mpr ⟨0 + (-b₁), Finset.mem_add.mpr ⟨0, Finset.mem_singleton_self 0,
        -b₁, Finset.mem_image_of_mem _ hb₁, rfl⟩, -b₂, Finset.mem_image_of_mem _ hb₂, rfl⟩
    · simp only [Specs.CombinatoricsHelpers.iterSum, sumset_eq_add]
      refine Finset.mem_add.mpr ⟨(0 + (-a₀)) + (-a₁), Finset.mem_add.mpr
        ⟨0 + (-a₀), Finset.mem_add.mpr ⟨0, Finset.mem_singleton_self 0,
          -a₀, Finset.mem_image_of_mem _ ha₀, rfl⟩,
        -a₁, Finset.mem_image_of_mem _ ha₁, rfl⟩,
        -a₂, Finset.mem_image_of_mem _ ha₂, rfl⟩
  have hcard_iter : ((Specs.MainStatement.sumset A ((A - A) + (A - A))).card : ℝ) ≤
      K ^ 5 * (A.card : ℝ) := by
    rw [sumset_eq_add]
    have h1' : ((A + ((A - A) + (A - A))).card : ℝ) ≤
        ((Specs.MainStatement.sumset
          (Specs.CombinatoricsHelpers.iterSum (A.image (-·)) 2)
          ((Specs.CombinatoricsHelpers.iterSum (A.image (-·)) 3).image (-·))).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hiter_sub)
    calc ((A + ((A - A) + (A - A))).card : ℝ)
        ≤ _ := h1'
      _ ≤ K ^ (2 + 3 : ℕ) * (A.card : ℝ) := hPR
      _ = K ^ 5 * (A.card : ℝ) := by norm_num
  obtain ⟨X, _, hXcard, hcov⟩ :=
    Impl.Combinatorics.SumsetFoundations.ruzsa_covering
      A ((A - A) + (A - A)) (K ^ 5) hA_ne hcard_iter
  refine ⟨X, hXcard, fun b hb => ?_⟩
  obtain ⟨x, hx, a₁, ha₁, a₂, ha₂, heq⟩ := hcov b hb
  refine Finset.mem_add.mpr ⟨x, hx, a₂ - a₁, Finset.mem_sub.mpr ⟨a₂, ha₂, a₁, ha₁, rfl⟩, ?_⟩
  calc x + (a₂ - a₁) = (x + a₂) - a₁ := by abel
    _ = (b + a₁) - a₁ := by rw [heq]
    _ = b := by abel

private lemma essContained_mul_self {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (A : Finset F) (K : ℝ) (h1 : (1 : F) ∈ A)
    (hAA : ((Specs.MainStatement.sumset
      (Specs.MainStatement.prodset A A)
      ((Specs.MainStatement.prodset A A).image (-·))).card : ℝ) ≤ K * (A.card : ℝ)) :
    EssContained (A * A) (A - A) K := by
  have hnegA_ne : (A.image (-·)).Nonempty := ⟨-1, Finset.mem_image_of_mem _ h1⟩
  have hsub : Specs.MainStatement.sumset (A.image (-·)) (A * A) ⊆
      Specs.MainStatement.sumset
        (Specs.MainStatement.prodset A A)
        ((Specs.MainStatement.prodset A A).image (-·)) := by
    rw [sumset_eq_add, sumset_neg_eq_sub, prodset_eq_mul]
    intro x hx
    rcases Finset.mem_add.mp hx with ⟨u, hu, p, hp, rfl⟩
    rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
    rcases Finset.mem_mul.mp hp with ⟨b, hb, c, hc, rfl⟩
    refine Finset.mem_sub.mpr ⟨b * c, Finset.mem_mul.mpr ⟨b, hb, c, hc, rfl⟩,
      a * 1, Finset.mem_mul.mpr ⟨a, ha, 1, h1, rfl⟩, by ring⟩
  have hnegA_card : (A.image (-·)).card = A.card :=
    Finset.card_image_of_injective A neg_injective
  have hcard : ((Specs.MainStatement.sumset (A.image (-·)) (A * A)).card : ℝ) ≤
      K * ((A.image (-·)).card : ℝ) := by
    rw [hnegA_card]
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hAA
  obtain ⟨X, _, hXcard, hcov⟩ :=
    Impl.Combinatorics.SumsetFoundations.ruzsa_covering (A.image (-·)) (A * A) K hnegA_ne hcard
  refine ⟨X, hXcard, fun p hp => ?_⟩
  obtain ⟨x, hx, u, hu, v, hv, heq⟩ := hcov p hp
  rcases Finset.mem_image.mp hu with ⟨a₁, ha₁, rfl⟩
  rcases Finset.mem_image.mp hv with ⟨a₂, ha₂, rfl⟩
  refine Finset.mem_add.mpr ⟨x, hx, a₁ - a₂, Finset.mem_sub.mpr ⟨a₁, ha₁, a₂, ha₂, rfl⟩, ?_⟩
  have hp_eq : p = x + (a₁ - a₂) := by
    calc p = p + (-a₁) + a₁ := by ring
      _ = x + (-a₂) + a₁ := by rw [heq]
      _ = x + (a₁ - a₂) := by ring
  exact hp_eq.symm

private lemma essContained_add {F : Type*} [AddCommGroup F] [DecidableEq F]
    {D B₁ B₂ : Finset F} {M₁ M₂ M_add : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hadd : EssContained (D + D) D M_add)
    (h₁ : EssContained B₁ D M₁) (h₂ : EssContained B₂ D M₂) :
    EssContained (B₁ + B₂) D (M₁ * M₂ * M_add) := by
  rcases hadd with ⟨X_add, hX_add, hDD⟩
  rcases h₁ with ⟨X₁, hX₁, hB₁⟩
  rcases h₂ with ⟨X₂, hX₂, hB₂⟩
  refine ⟨X₁ + X₂ + X_add, ?_, ?_⟩
  · have hle : ((X₁ + X₂ + X_add).card : ℝ) ≤ (X₁.card : ℝ) * (X₂.card : ℝ) * (X_add.card : ℝ) := by
      have h1 : (X₁ + X₂ + X_add).card ≤ (X₁ + X₂).card * X_add.card := card_add_le_mul _ _
      have h2 : (X₁ + X₂).card ≤ X₁.card * X₂.card := card_add_le_mul _ _
      have h3 : (X₁ + X₂ + X_add).card ≤ X₁.card * X₂.card * X_add.card :=
        h1.trans (Nat.mul_le_mul_right _ h2)
      exact_mod_cast h3
    calc ((X₁ + X₂ + X_add).card : ℝ)
        ≤ (X₁.card : ℝ) * (X₂.card : ℝ) * (X_add.card : ℝ) := hle
      _ ≤ M₁ * M₂ * M_add := by gcongr
  · intro z hz
    rcases Finset.mem_add.mp hz with ⟨b₁, hb₁, b₂, hb₂, rfl⟩
    rcases Finset.mem_add.mp (hB₁ hb₁) with ⟨x₁, hx₁, d₁, hd₁, rfl⟩
    rcases Finset.mem_add.mp (hB₂ hb₂) with ⟨x₂, hx₂, d₂, hd₂, rfl⟩
    have hd₁₂ : d₁ + d₂ ∈ D + D := Finset.mem_add.mpr ⟨d₁, hd₁, d₂, hd₂, rfl⟩
    rcases Finset.mem_add.mp (hDD hd₁₂) with ⟨xa, hxa, d, hd, heq⟩
    refine Finset.mem_add.mpr ⟨(x₁ + x₂) + xa,
      Finset.mem_add.mpr ⟨x₁ + x₂, Finset.mem_add.mpr ⟨x₁, hx₁, x₂, hx₂, rfl⟩, xa, hxa, rfl⟩,
      d, hd, ?_⟩
    calc (x₁ + x₂) + xa + d = (x₁ + x₂) + (xa + d) := by abel
      _ = (x₁ + x₂) + (d₁ + d₂) := by rw [heq]
      _ = (x₁ + d₁) + (x₂ + d₂) := by abel

private lemma essContained_neg {F : Type*} [AddCommGroup F] [DecidableEq F]
    {A B : Finset F} {M : ℝ} (h : EssContained B (A - A) M) :
    EssContained (B.image (-·)) (A - A) M := by
  rcases h with ⟨X, hX, hB⟩
  refine ⟨X.image (-·), ?_, ?_⟩
  · exact (Nat.cast_le.mpr Finset.card_image_le).trans hX
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨b, hb, rfl⟩
    rcases Finset.mem_add.mp (hB hb) with ⟨x, hx, d, hd, rfl⟩
    rcases Finset.mem_sub.mp hd with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
    refine Finset.mem_add.mpr ⟨-x, Finset.mem_image_of_mem _ hx,
      a₂ - a₁, Finset.mem_sub.mpr ⟨a₂, ha₂, a₁, ha₁, rfl⟩, by abel⟩

private lemma essContained_sub {F : Type*} [AddCommGroup F] [DecidableEq F]
    {A B₁ B₂ : Finset F} {M₁ M₂ M_add : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hadd : EssContained ((A - A) + (A - A)) (A - A) M_add)
    (h₁ : EssContained B₁ (A - A) M₁) (h₂ : EssContained B₂ (A - A) M₂) :
    EssContained (B₁ - B₂) (A - A) (M₁ * M₂ * M_add) := by
  rw [← sumset_neg_eq_sub, sumset_eq_add]
  exact essContained_add hM₁ hM₂ hadd h₁ (essContained_neg h₂)

private lemma essContained_biUnion {F : Type*} [Add F] [DecidableEq F]
    {S : Finset F} {C : Finset F} {f : F → Finset F} {M₁ M₂ : ℝ}
    (hS : (S.card : ℝ) ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hf : ∀ s ∈ S, EssContained (f s) C M₂) :
    EssContained (S.biUnion f) C (M₁ * M₂) := by
  classical
  let X_of : F → Finset F := fun s =>
    if hs : s ∈ S then Classical.choose (hf s hs) else ∅
  have hX_of_card : ∀ s ∈ S, ((X_of s).card : ℝ) ≤ M₂ := by
    intro s hs
    simp only [X_of, dif_pos hs]
    exact (Classical.choose_spec (hf s hs)).1
  have hX_of_sub : ∀ s ∈ S, f s ⊆ X_of s + C := by
    intro s hs
    simp only [X_of, dif_pos hs]
    exact (Classical.choose_spec (hf s hs)).2
  refine ⟨S.biUnion X_of, ?_, ?_⟩
  · have hle : ((S.biUnion X_of).card : ℝ) ≤ ∑ s ∈ S, ((X_of s).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    calc ((S.biUnion X_of).card : ℝ)
        ≤ ∑ s ∈ S, ((X_of s).card : ℝ) := hle
      _ ≤ ∑ _ ∈ S, M₂ := Finset.sum_le_sum hX_of_card
      _ = (S.card : ℝ) * M₂ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ M₁ * M₂ := by gcongr
  · intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨s, hs, hzs⟩
    rcases Finset.mem_add.mp (hX_of_sub s hs hzs) with ⟨x, hx, c, hc, rfl⟩
    exact Finset.mem_add.mpr ⟨x, Finset.mem_biUnion.mpr ⟨s, hs, hx⟩, c, hc, rfl⟩

private lemma good_zero {F : Type*} [Field F] [DecidableEq F]
    (A : Finset F) (h1 : (1 : F) ∈ A) : Good A 0 1 := by
  refine ⟨{0}, by simp, fun z hz => ?_⟩
  rcases Finset.mem_image.mp hz with ⟨a, _, rfl⟩
  refine Finset.mem_add.mpr ⟨0, Finset.mem_singleton_self 0,
    1 - 1, Finset.mem_sub.mpr ⟨1, h1, 1, h1, rfl⟩, by ring⟩

private lemma good_one {F : Type*} [Field F] [DecidableEq F]
    (A : Finset F) (h1 : (1 : F) ∈ A) : Good A 1 1 := by
  refine ⟨{1}, by simp, fun z hz => ?_⟩
  rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
  refine Finset.mem_add.mpr ⟨1, Finset.mem_singleton_self 1,
    a - 1, Finset.mem_sub.mpr ⟨a, ha, 1, h1, rfl⟩, by ring⟩

private lemma good_of_mem {F : Type*} [Field F] [DecidableEq F]
    {A : Finset F} {K : ℝ} (hAA : EssContained (A * A) (A - A) K)
    {a : F} (ha : a ∈ A) : Good A a K := by
  refine essContained_mono ?_ le_rfl hAA
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨b, hb, rfl⟩
  exact Finset.mem_mul.mpr ⟨a, ha, b, hb, rfl⟩

private lemma good_add {F : Type*} [Field F] [DecidableEq F]
    {A : Finset F} {x y : F} {M₁ M₂ M_add : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hadd : EssContained ((A - A) + (A - A)) (A - A) M_add)
    (hx : Good A x M₁) (hy : Good A y M₂) :
    Good A (x + y) (M₁ * M₂ * M_add) := by
  refine essContained_mono ?_ le_rfl (essContained_add hM₁ hM₂ hadd hx hy)
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
  exact Finset.mem_add.mpr ⟨x * a, Finset.mem_image_of_mem _ ha,
    y * a, Finset.mem_image_of_mem _ ha, by ring⟩

private lemma good_sub {F : Type*} [Field F] [DecidableEq F]
    {A : Finset F} {x y : F} {M₁ M₂ M_add : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hadd : EssContained ((A - A) + (A - A)) (A - A) M_add)
    (hx : Good A x M₁) (hy : Good A y M₂) :
    Good A (x - y) (M₁ * M₂ * M_add) := by
  refine essContained_mono ?_ le_rfl (essContained_sub hM₁ hM₂ hadd hx hy)
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
  exact Finset.mem_sub.mpr ⟨x * a, Finset.mem_image_of_mem _ ha,
    y * a, Finset.mem_image_of_mem _ ha, by ring⟩

private lemma good_mul {F : Type*} [Field F] [DecidableEq F]
    {A : Finset F} {x y : F} {M₁ M₂ M_add : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hadd : EssContained ((A - A) + (A - A)) (A - A) M_add)
    (hx : Good A x M₁) (hy : Good A y M₂) :
    Good A (x * y) (M₁ * (M₂ * M₂ * M_add)) := by
  rcases hx with ⟨X₁, hX₁, hsub₁⟩
  have hy_sub : EssContained (A.image (y * ·) - A.image (y * ·)) (A - A) (M₂ * M₂ * M_add) :=
    essContained_sub hM₂ hM₂ hadd hy hy
  rcases hy_sub with ⟨X₂, hX₂, hsub₂⟩
  refine ⟨X₁.image (y * ·) + X₂, ?_, ?_⟩
  · have hle : ((X₁.image (y * ·) + X₂).card : ℝ) ≤ (X₁.card : ℝ) * (X₂.card : ℝ) := by
      have h1 : (X₁.image (y * ·) + X₂).card ≤ (X₁.image (y * ·)).card * X₂.card := card_add_le_mul _ _
      have h2 : (X₁.image (y * ·)).card ≤ X₁.card := Finset.card_image_le
      exact_mod_cast h1.trans (Nat.mul_le_mul_right _ h2)
    calc ((X₁.image (y * ·) + X₂).card : ℝ)
        ≤ (X₁.card : ℝ) * (X₂.card : ℝ) := hle
      _ ≤ M₁ * (M₂ * M₂ * M_add) := by gcongr
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
    have hxa : x * a ∈ X₁ + (A - A) := hsub₁ (Finset.mem_image_of_mem _ ha)
    rcases Finset.mem_add.mp hxa with ⟨x₁, hx₁, d, hd, hxa_eq⟩
    rcases Finset.mem_sub.mp hd with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
    have hy_mem : y * a₁ - y * a₂ ∈ A.image (y * ·) - A.image (y * ·) :=
      Finset.mem_sub.mpr ⟨y * a₁, Finset.mem_image_of_mem _ ha₁,
        y * a₂, Finset.mem_image_of_mem _ ha₂, rfl⟩
    rcases Finset.mem_add.mp (hsub₂ hy_mem) with ⟨x₂, hx₂, d', hd', hy_eq⟩
    refine Finset.mem_add.mpr ⟨y * x₁ + x₂,
      Finset.mem_add.mpr ⟨y * x₁, Finset.mem_image_of_mem _ hx₁, x₂, hx₂, rfl⟩,
      d', hd', ?_⟩
    calc (y * x₁ + x₂) + d' = y * x₁ + (x₂ + d') := by ring
      _ = y * x₁ + (y * a₁ - y * a₂) := by rw [hy_eq]
      _ = y * (x₁ + (a₁ - a₂)) := by ring
      _ = y * (x * a) := by rw [hxa_eq]
      _ = x * y * a := by ring

private lemma essContained_poly {n : ℕ} (p : Specs.CombinatoricsHelpers.PolyExpr n) :
    ∃ d : ℕ, 1 ≤ d ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (A : Finset F) (K : ℝ),
        1 ≤ K → (1 : F) ∈ A →
        ((Specs.MainStatement.sumset
          (Specs.MainStatement.prodset A A)
          ((Specs.MainStatement.prodset A A).image (-·))).card : ℝ) ≤
          K * (A.card : ℝ) →
        EssContained (Specs.CombinatoricsHelpers.evalPolySet F A p) (A - A) (K ^ d) ∧
        (∀ v ∈ Specs.CombinatoricsHelpers.evalPolySet F A p, Good A v (K ^ d)) := by
  induction p with
  | var i =>
    refine ⟨1, le_rfl, fun F _ _ _ A K hK h1 hAA => ?_⟩
    have hK_pow : (1 : ℝ) ≤ K ^ (1 : ℕ) := by simpa using hK
    have hsubA : Specs.CombinatoricsHelpers.evalPolySet F A (.var i) ⊆ A := by
      intro z hz
      simp only [Specs.CombinatoricsHelpers.evalPolySet, Finset.mem_image,
        Fintype.mem_piFinset, Specs.CombinatoricsHelpers.evalPoly] at hz
      rcases hz with ⟨x, hx, rfl⟩
      exact hx i
    have hA_ess : EssContained A (A - A) (K ^ (1 : ℕ)) := by
      refine ⟨{1}, by simpa using hK, fun a ha => ?_⟩
      exact Finset.mem_add.mpr ⟨1, Finset.mem_singleton_self 1,
        a - 1, Finset.mem_sub.mpr ⟨a, ha, 1, h1, rfl⟩, by ring⟩
    have hmul := essContained_mul_self A K h1 hAA
    refine ⟨essContained_mono hsubA le_rfl hA_ess, fun v hv => ?_⟩
    simpa using good_of_mem hmul (hsubA hv)
  | zero =>
    refine ⟨1, le_rfl, fun F _ _ _ A K hK h1 _ => ?_⟩
    have hsub0 : Specs.CombinatoricsHelpers.evalPolySet F A (.zero : Specs.CombinatoricsHelpers.PolyExpr n) ⊆ ({0} : Finset F) := by
      intro z hz
      simp only [Specs.CombinatoricsHelpers.evalPolySet, Finset.mem_image,
        Specs.CombinatoricsHelpers.evalPoly] at hz
      rcases hz with ⟨_, _, rfl⟩
      exact Finset.mem_singleton_self 0
    have h0_ess : EssContained ({0} : Finset F) (A - A) (K ^ (1 : ℕ)) := by
      refine ⟨{0}, by simpa using hK, fun z hz => ?_⟩
      rw [Finset.mem_singleton.mp hz]
      exact Finset.mem_add.mpr ⟨0, Finset.mem_singleton_self 0,
        1 - 1, Finset.mem_sub.mpr ⟨1, h1, 1, h1, rfl⟩, by ring⟩
    refine ⟨essContained_mono hsub0 le_rfl h0_ess, fun v hv => ?_⟩
    rw [Finset.mem_singleton.mp (hsub0 hv)]
    exact essContained_mono Finset.Subset.rfl (by simpa using hK) (good_zero A h1)
  | one =>
    refine ⟨1, le_rfl, fun F _ _ _ A K hK h1 _ => ?_⟩
    have hsub1 : Specs.CombinatoricsHelpers.evalPolySet F A (.one : Specs.CombinatoricsHelpers.PolyExpr n) ⊆ ({1} : Finset F) := by
      intro z hz
      simp only [Specs.CombinatoricsHelpers.evalPolySet, Finset.mem_image,
        Specs.CombinatoricsHelpers.evalPoly] at hz
      rcases hz with ⟨_, _, rfl⟩
      exact Finset.mem_singleton_self 1
    have h1_ess : EssContained ({1} : Finset F) (A - A) (K ^ (1 : ℕ)) := by
      refine ⟨{1}, by simpa using hK, fun z hz => ?_⟩
      rw [Finset.mem_singleton.mp hz]
      exact Finset.mem_add.mpr ⟨1, Finset.mem_singleton_self 1,
        1 - 1, Finset.mem_sub.mpr ⟨1, h1, 1, h1, rfl⟩, by ring⟩
    refine ⟨essContained_mono hsub1 le_rfl h1_ess, fun v hv => ?_⟩
    rw [Finset.mem_singleton.mp (hsub1 hv)]
    exact essContained_mono Finset.Subset.rfl (by simpa using hK) (good_one A h1)
  | add p q ihp ihq =>
    rcases ihp with ⟨d₁, hd₁, hp⟩
    rcases ihq with ⟨d₂, hd₂, hq⟩
    refine ⟨d₁ + d₂ + 5, by omega, fun F _ _ _ A K hK h1 hAA => ?_⟩
    have hKpos : (0 : ℝ) ≤ K := zero_le_one.trans hK
    have hadd := essContained_add_self A K h1 hAA
    obtain ⟨hp_ess, hp_good⟩ := hp F A K hK h1 hAA
    obtain ⟨hq_ess, hq_good⟩ := hq F A K hK h1 hAA
    have hpow_eq : K ^ d₁ * K ^ d₂ * K ^ 5 = K ^ (d₁ + d₂ + 5 : ℕ) := by
      rw [← pow_add, ← pow_add]
    have hsub_add : Specs.CombinatoricsHelpers.evalPolySet F A (.add p q) ⊆
        Specs.CombinatoricsHelpers.evalPolySet F A p +
        Specs.CombinatoricsHelpers.evalPolySet F A q := by
      intro z hz
      simp only [Specs.CombinatoricsHelpers.evalPolySet, Finset.mem_image,
        Fintype.mem_piFinset, Specs.CombinatoricsHelpers.evalPoly] at hz
      rcases hz with ⟨x, hx, rfl⟩
      exact Finset.mem_add.mpr
        ⟨Specs.CombinatoricsHelpers.evalPoly x p,
          Finset.mem_image.mpr ⟨x, Fintype.mem_piFinset.mpr hx, rfl⟩,
         Specs.CombinatoricsHelpers.evalPoly x q,
          Finset.mem_image.mpr ⟨x, Fintype.mem_piFinset.mpr hx, rfl⟩, rfl⟩
    refine ⟨?_, fun v hv => ?_⟩
    · rw [← hpow_eq]
      exact essContained_mono hsub_add le_rfl
        (essContained_add (pow_nonneg hKpos _) (pow_nonneg hKpos _) hadd hp_ess hq_ess)
    · rcases Finset.mem_add.mp (hsub_add hv) with ⟨u, hu, w, hw, rfl⟩
      rw [← hpow_eq]
      exact good_add (pow_nonneg hKpos _) (pow_nonneg hKpos _) hadd (hp_good u hu) (hq_good w hw)
  | sub p q ihp ihq =>
    rcases ihp with ⟨d₁, hd₁, hp⟩
    rcases ihq with ⟨d₂, hd₂, hq⟩
    refine ⟨d₁ + d₂ + 5, by omega, fun F _ _ _ A K hK h1 hAA => ?_⟩
    have hKpos : (0 : ℝ) ≤ K := zero_le_one.trans hK
    have hadd := essContained_add_self A K h1 hAA
    obtain ⟨hp_ess, hp_good⟩ := hp F A K hK h1 hAA
    obtain ⟨hq_ess, hq_good⟩ := hq F A K hK h1 hAA
    have hpow_eq : K ^ d₁ * K ^ d₂ * K ^ 5 = K ^ (d₁ + d₂ + 5 : ℕ) := by
      rw [← pow_add, ← pow_add]
    have hsub_sub : Specs.CombinatoricsHelpers.evalPolySet F A (.sub p q) ⊆
        Specs.CombinatoricsHelpers.evalPolySet F A p -
        Specs.CombinatoricsHelpers.evalPolySet F A q := by
      intro z hz
      simp only [Specs.CombinatoricsHelpers.evalPolySet, Finset.mem_image,
        Fintype.mem_piFinset, Specs.CombinatoricsHelpers.evalPoly] at hz
      rcases hz with ⟨x, hx, rfl⟩
      exact Finset.mem_sub.mpr
        ⟨Specs.CombinatoricsHelpers.evalPoly x p,
          Finset.mem_image.mpr ⟨x, Fintype.mem_piFinset.mpr hx, rfl⟩,
         Specs.CombinatoricsHelpers.evalPoly x q,
          Finset.mem_image.mpr ⟨x, Fintype.mem_piFinset.mpr hx, rfl⟩, rfl⟩
    refine ⟨?_, fun v hv => ?_⟩
    · rw [← hpow_eq]
      exact essContained_mono hsub_sub le_rfl
        (essContained_sub (pow_nonneg hKpos _) (pow_nonneg hKpos _) hadd hp_ess hq_ess)
    · rcases Finset.mem_sub.mp (hsub_sub hv) with ⟨u, hu, w, hw, rfl⟩
      rw [← hpow_eq]
      exact good_sub (pow_nonneg hKpos _) (pow_nonneg hKpos _) hadd (hp_good u hu) (hq_good w hw)
  | mul p q ihp ihq =>
    rcases ihp with ⟨d₁, hd₁, hp⟩
    rcases ihq with ⟨d₂, hd₂, hq⟩
    let d_ess : ℕ := 5 * d₁ + 5 * d₂ + 92
    let d_good : ℕ := d₁ + 2 * d₂ + 5
    refine ⟨max d_ess d_good, le_trans (by omega) (le_max_left _ _),
      fun F _ _ _ A K hK h1 hAA => ?_⟩
    have hKpos : (0 : ℝ) ≤ K := zero_le_one.trans hK
    have hadd := essContained_add_self A K h1 hAA
    have hmul := essContained_mul_self A K h1 hAA
    obtain ⟨⟨X₁, hX₁, hS₁⟩, hp_good⟩ := hp F A K hK h1 hAA
    obtain ⟨⟨X₂, hX₂, hS₂⟩, hq_good⟩ := hq F A K hK h1 hAA
    let S₁ := Specs.CombinatoricsHelpers.evalPolySet F A p
    let S₂ := Specs.CombinatoricsHelpers.evalPolySet F A q
    let X₁' := X₁.filter fun x₁ => ∃ s₁ ∈ S₁, ∃ a₁ ∈ A, ∃ b₁ ∈ A, x₁ = s₁ - (a₁ - b₁)
    let X₂' := X₂.filter fun x₂ => ∃ s₂ ∈ S₂, ∃ a₂ ∈ A, ∃ b₂ ∈ A, x₂ = s₂ - (a₂ - b₂)
    have hX₁'_card : (X₁'.card : ℝ) ≤ K ^ d₁ :=
      (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans hX₁
    have hX₂'_card : (X₂'.card : ℝ) ≤ K ^ d₂ :=
      (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans hX₂
    have hX₁'_good : ∀ x₁ ∈ X₁', Good A x₁ (K ^ (d₁ + 12)) := by
      intro x₁ hx₁
      rcases (Finset.mem_filter.mp hx₁).2 with ⟨s₁, hs₁, a₁, ha₁, b₁, hb₁, rfl⟩
      have hx_eq : s₁ - (a₁ - b₁) = (s₁ - a₁) + b₁ := by ring
      have hpow : (K ^ d₁ * K * K ^ 5) * K * K ^ 5 = K ^ (d₁ + 12 : ℕ) := by
        rw [show d₁ + 12 = d₁ + 1 + 5 + 1 + 5 by omega]
        simp only [pow_add, pow_one]
      rw [hx_eq, ← hpow]
      exact good_add (by positivity) hKpos hadd
        (good_sub (pow_nonneg hKpos _) hKpos hadd (hp_good s₁ hs₁) (good_of_mem hmul ha₁))
        (good_of_mem hmul hb₁)
    have hX₂'_good : ∀ x₂ ∈ X₂', Good A x₂ (K ^ (d₂ + 12)) := by
      intro x₂ hx₂
      rcases (Finset.mem_filter.mp hx₂).2 with ⟨s₂, hs₂, a₂, ha₂, b₂, hb₂, rfl⟩
      have hx_eq : s₂ - (a₂ - b₂) = (s₂ - a₂) + b₂ := by ring
      have hpow : (K ^ d₂ * K * K ^ 5) * K * K ^ 5 = K ^ (d₂ + 12 : ℕ) := by
        rw [show d₂ + 12 = d₂ + 1 + 5 + 1 + 5 by omega]
        simp only [pow_add, pow_one]
      rw [hx_eq, ← hpow]
      exact good_add (by positivity) hKpos hadd
        (good_sub (pow_nonneg hKpos _) hKpos hadd (hq_good s₂ hs₂) (good_of_mem hmul ha₂))
        (good_of_mem hmul hb₂)
    have hS₁' : S₁ ⊆ X₁' + (A - A) := by
      intro s₁ hs₁
      rcases Finset.mem_add.mp (hS₁ hs₁) with ⟨x₁, hx₁, d, hd, heq⟩
      rcases Finset.mem_sub.mp hd with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
      refine Finset.mem_add.mpr ⟨x₁, Finset.mem_filter.mpr ⟨hx₁, s₁, hs₁, a₁, ha₁, b₁, hb₁, ?_⟩,
        a₁ - b₁, Finset.mem_sub.mpr ⟨a₁, ha₁, b₁, hb₁, rfl⟩, heq⟩
      rw [← heq]; ring
    have hS₂' : S₂ ⊆ X₂' + (A - A) := by
      intro s₂ hs₂
      rcases Finset.mem_add.mp (hS₂ hs₂) with ⟨x₂, hx₂, d, hd, heq⟩
      rcases Finset.mem_sub.mp hd with ⟨a₂, ha₂, b₂, hb₂, rfl⟩
      refine Finset.mem_add.mpr ⟨x₂, Finset.mem_filter.mpr ⟨hx₂, s₂, hs₂, a₂, ha₂, b₂, hb₂, ?_⟩,
        a₂ - b₂, Finset.mem_sub.mpr ⟨a₂, ha₂, b₂, hb₂, rfl⟩, heq⟩
      rw [← heq]; ring
    let T₀ := X₁' * X₂'
    let T₁ := X₁'.biUnion fun x₁ => A.image (x₁ * ·)
    let T₃ := X₂'.biUnion fun x₂ => A.image (x₂ * ·)
    let T₅ := A * A
    have hT₀ : EssContained T₀ (A - A) (K ^ (d₁ + d₂)) := by
      refine ⟨T₀, ?_, fun z hz => ?_⟩
      · have hle : (T₀.card : ℝ) ≤ (X₁'.card : ℝ) * (X₂'.card : ℝ) := by
          exact_mod_cast card_mul_le_mul X₁' X₂'
        calc (T₀.card : ℝ) ≤ (X₁'.card : ℝ) * (X₂'.card : ℝ) := hle
          _ ≤ K ^ d₁ * K ^ d₂ := by gcongr
          _ = K ^ (d₁ + d₂) := (pow_add K d₁ d₂).symm
      · exact Finset.mem_add.mpr ⟨z, hz, 1 - 1, Finset.mem_sub.mpr ⟨1, h1, 1, h1, rfl⟩, by ring⟩
    have hT₁ : EssContained T₁ (A - A) (K ^ (2 * d₁ + 12)) := by
      have hpow : K ^ d₁ * K ^ (d₁ + 12) = K ^ (2 * d₁ + 12) := by
        rw [← pow_add]; congr 1; omega
      rw [← hpow]
      exact essContained_biUnion hX₁'_card (pow_nonneg hKpos _) hX₁'_good
    have hT₃ : EssContained T₃ (A - A) (K ^ (2 * d₂ + 12)) := by
      have hpow : K ^ d₂ * K ^ (d₂ + 12) = K ^ (2 * d₂ + 12) := by
        rw [← pow_add]; congr 1; omega
      rw [← hpow]
      exact essContained_biUnion hX₂'_card (pow_nonneg hKpos _) hX₂'_good
    have hT₁_sub : EssContained (T₁ - T₁) (A - A) (K ^ (4 * d₁ + 29)) := by
      have hpow : K ^ (2 * d₁ + 12) * K ^ (2 * d₁ + 12) * K ^ 5 = K ^ (4 * d₁ + 29) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [← hpow]
      exact essContained_sub (pow_nonneg hKpos _) (pow_nonneg hKpos _) hadd hT₁ hT₁
    have hT₃_sub : EssContained (T₃ - T₃) (A - A) (K ^ (4 * d₂ + 29)) := by
      have hpow : K ^ (2 * d₂ + 12) * K ^ (2 * d₂ + 12) * K ^ 5 = K ^ (4 * d₂ + 29) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [← hpow]
      exact essContained_sub (pow_nonneg hKpos _) (pow_nonneg hKpos _) hadd hT₃ hT₃
    have hT₅_sub : EssContained (T₅ - T₅) (A - A) (K ^ 7) := by
      have hpow : K * K * K ^ 5 = K ^ 7 := by ring
      rw [← hpow]
      exact essContained_sub hKpos hKpos hadd hmul hmul
    have hcomb1 : EssContained (T₀ + (T₁ - T₁)) (A - A) (K ^ (5 * d₁ + d₂ + 34)) := by
      have hpow : K ^ (d₁ + d₂) * K ^ (4 * d₁ + 29) * K ^ 5 = K ^ (5 * d₁ + d₂ + 34) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [← hpow]
      exact essContained_add (pow_nonneg hKpos _) (pow_nonneg hKpos _) hadd hT₀ hT₁_sub
    have hcomb2 : EssContained ((T₀ + (T₁ - T₁)) + (T₃ - T₃)) (A - A)
        (K ^ (5 * d₁ + 5 * d₂ + 68)) := by
      have hpow : K ^ (5 * d₁ + d₂ + 34) * K ^ (4 * d₂ + 29) * K ^ 5 =
          K ^ (5 * d₁ + 5 * d₂ + 68) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [← hpow]
      exact essContained_add (pow_nonneg hKpos _) (pow_nonneg hKpos _) hadd hcomb1 hT₃_sub
    have hcomb3 : EssContained (((T₀ + (T₁ - T₁)) + (T₃ - T₃)) + (T₅ - T₅)) (A - A)
        (K ^ (5 * d₁ + 5 * d₂ + 80)) := by
      have hpow : K ^ (5 * d₁ + 5 * d₂ + 68) * K ^ 7 * K ^ 5 = K ^ (5 * d₁ + 5 * d₂ + 80) := by
        rw [← pow_add, ← pow_add]
      rw [← hpow]
      exact essContained_add (pow_nonneg hKpos _) (pow_nonneg hKpos _) hadd hcomb2 hT₅_sub
    have hcomb4 : EssContained ((((T₀ + (T₁ - T₁)) + (T₃ - T₃)) + (T₅ - T₅)) - (T₅ - T₅)) (A - A)
        (K ^ (5 * d₁ + 5 * d₂ + 92)) := by
      have hpow : K ^ (5 * d₁ + 5 * d₂ + 80) * K ^ 7 * K ^ 5 = K ^ (5 * d₁ + 5 * d₂ + 92) := by
        rw [← pow_add, ← pow_add]
      rw [← hpow]
      exact essContained_sub (pow_nonneg hKpos _) (pow_nonneg hKpos _) hadd hcomb3 hT₅_sub
    have hsub_mul : Specs.CombinatoricsHelpers.evalPolySet F A (.mul p q) ⊆
        (((T₀ + (T₁ - T₁)) + (T₃ - T₃)) + (T₅ - T₅)) - (T₅ - T₅) := by
      intro z hz
      simp only [Specs.CombinatoricsHelpers.evalPolySet, Finset.mem_image,
        Fintype.mem_piFinset, Specs.CombinatoricsHelpers.evalPoly] at hz
      rcases hz with ⟨x, hx, rfl⟩
      have hs₁ : Specs.CombinatoricsHelpers.evalPoly x p ∈ S₁ :=
        Finset.mem_image.mpr ⟨x, Fintype.mem_piFinset.mpr hx, rfl⟩
      have hs₂ : Specs.CombinatoricsHelpers.evalPoly x q ∈ S₂ :=
        Finset.mem_image.mpr ⟨x, Fintype.mem_piFinset.mpr hx, rfl⟩
      rcases Finset.mem_add.mp (hS₁' hs₁) with ⟨x₁, hx₁, d₁', hd₁', heq₁⟩
      rcases Finset.mem_sub.mp hd₁' with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
      rcases Finset.mem_add.mp (hS₂' hs₂) with ⟨x₂, hx₂, d₂', hd₂', heq₂⟩
      rcases Finset.mem_sub.mp hd₂' with ⟨a₂, ha₂, b₂, hb₂, rfl⟩
      have h_id : Specs.CombinatoricsHelpers.evalPoly x p * Specs.CombinatoricsHelpers.evalPoly x q =
          (((x₁ * x₂ + (x₁ * a₂ - x₁ * b₂)) + (x₂ * a₁ - x₂ * b₁)) + (a₁ * a₂ - a₁ * b₂)) -
            (b₁ * a₂ - b₁ * b₂) := by
        rw [← heq₁, ← heq₂]; ring
      rw [h_id]
      refine Finset.mem_sub.mpr ⟨_, Finset.mem_add.mpr ⟨_, Finset.mem_add.mpr ⟨_,
        Finset.mem_add.mpr ⟨x₁ * x₂, Finset.mem_mul.mpr ⟨x₁, hx₁, x₂, hx₂, rfl⟩,
          x₁ * a₂ - x₁ * b₂, Finset.mem_sub.mpr
            ⟨x₁ * a₂, Finset.mem_biUnion.mpr ⟨x₁, hx₁, Finset.mem_image_of_mem _ ha₂⟩,
             x₁ * b₂, Finset.mem_biUnion.mpr ⟨x₁, hx₁, Finset.mem_image_of_mem _ hb₂⟩, rfl⟩,
          rfl⟩,
        x₂ * a₁ - x₂ * b₁, Finset.mem_sub.mpr
          ⟨x₂ * a₁, Finset.mem_biUnion.mpr ⟨x₂, hx₂, Finset.mem_image_of_mem _ ha₁⟩,
           x₂ * b₁, Finset.mem_biUnion.mpr ⟨x₂, hx₂, Finset.mem_image_of_mem _ hb₁⟩, rfl⟩,
        rfl⟩,
        a₁ * a₂ - a₁ * b₂, Finset.mem_sub.mpr
          ⟨a₁ * a₂, Finset.mem_mul.mpr ⟨a₁, ha₁, a₂, ha₂, rfl⟩,
           a₁ * b₂, Finset.mem_mul.mpr ⟨a₁, ha₁, b₂, hb₂, rfl⟩, rfl⟩,
        rfl⟩,
        b₁ * a₂ - b₁ * b₂, Finset.mem_sub.mpr
          ⟨b₁ * a₂, Finset.mem_mul.mpr ⟨b₁, hb₁, a₂, ha₂, rfl⟩,
           b₁ * b₂, Finset.mem_mul.mpr ⟨b₁, hb₁, b₂, hb₂, rfl⟩, rfl⟩,
        rfl⟩
    have hpow_ess : K ^ d_ess ≤ K ^ (max d_ess d_good) :=
      pow_le_pow_right₀ hK (le_max_left _ _)
    have hpow_good : K ^ d_good ≤ K ^ (max d_ess d_good) :=
      pow_le_pow_right₀ hK (le_max_right _ _)
    refine ⟨essContained_mono hsub_mul hpow_ess hcomb4, fun v hv => ?_⟩
    simp only [Specs.CombinatoricsHelpers.evalPolySet, Finset.mem_image,
      Fintype.mem_piFinset, Specs.CombinatoricsHelpers.evalPoly] at hv
    rcases hv with ⟨x, hx, rfl⟩
    have hs₁ : Specs.CombinatoricsHelpers.evalPoly x p ∈ S₁ :=
      Finset.mem_image.mpr ⟨x, Fintype.mem_piFinset.mpr hx, rfl⟩
    have hs₂ : Specs.CombinatoricsHelpers.evalPoly x q ∈ S₂ :=
      Finset.mem_image.mpr ⟨x, Fintype.mem_piFinset.mpr hx, rfl⟩
    have hgood_mul : Good A (Specs.CombinatoricsHelpers.evalPoly x p *
        Specs.CombinatoricsHelpers.evalPoly x q) (K ^ d_good) := by
      have hpow : K ^ d₁ * (K ^ d₂ * K ^ d₂ * K ^ 5) = K ^ d_good := by
        dsimp [d_good]; rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
      rw [← hpow]
      exact good_mul (pow_nonneg hKpos _) (pow_nonneg hKpos _) hadd
        (hp_good _ hs₁) (hq_good _ hs₂)
    exact essContained_mono Finset.Subset.rfl hpow_good hgood_mul

/-- Iterated polynomial sum-product estimate (Lemma 3.1). -/
theorem iterated_poly_estimate :
    ∀ (n : ℕ) (p : Specs.CombinatoricsHelpers.PolyExpr n),
      ∃ C_p : ℝ, 0 < C_p ∧
        ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (A : Finset F) (K : ℝ),
          1 ≤ K → (1 : F) ∈ A →
          ((Specs.MainStatement.sumset
            (Specs.MainStatement.prodset A A)
            ((Specs.MainStatement.prodset A A).image (-·))).card : ℝ) ≤
            K * (A.card : ℝ) →
          ((Specs.CombinatoricsHelpers.evalPolySet F A p).card : ℝ) ≤
            C_p * K ^ C_p * (A.card : ℝ) := by
  intro n p
  obtain ⟨d, hd, hpoly⟩ := essContained_poly p
  refine ⟨(d + 1 : ℝ), by positivity, fun F _ _ _ A K hK h1 hAA => ?_⟩
  obtain ⟨⟨X, hX, hsub⟩, _⟩ := hpoly F A K hK h1 hAA
  have hsub_A : Specs.MainStatement.sumset A (A.image (-·)) ⊆
      Specs.MainStatement.sumset
        (Specs.MainStatement.prodset A A)
        ((Specs.MainStatement.prodset A A).image (-·)) := by
    rw [sumset_neg_eq_sub, sumset_neg_eq_sub, prodset_eq_mul]
    intro x hx
    rcases Finset.mem_sub.mp hx with ⟨a, ha, b, hb, rfl⟩
    exact Finset.mem_sub.mpr ⟨a * 1, Finset.mem_mul.mpr ⟨a, ha, 1, h1, rfl⟩,
      b * 1, Finset.mem_mul.mpr ⟨b, hb, 1, h1, rfl⟩, by simp⟩
  have hD_card : ((A - A).card : ℝ) ≤ K * (A.card : ℝ) := by
    rw [← sumset_neg_eq_sub]
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub_A)).trans hAA
  have hcard1 : ((Specs.CombinatoricsHelpers.evalPolySet F A p).card : ℝ) ≤
      (X.card : ℝ) * ((A - A).card : ℝ) := by
    have hle : (Specs.CombinatoricsHelpers.evalPolySet F A p).card ≤ X.card * (A - A).card :=
      (Finset.card_le_card hsub).trans (card_add_le_mul X (A - A))
    exact_mod_cast hle
  have hKpos : (0 : ℝ) < K := lt_of_lt_of_le one_pos hK
  have hpow_nat : K ^ (d + 1 : ℕ) = K ^ ((d + 1 : ℕ) : ℝ) := (Real.rpow_natCast K (d + 1)).symm
  have hd_le : (1 : ℝ) ≤ (d : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  calc ((Specs.CombinatoricsHelpers.evalPolySet F A p).card : ℝ)
      ≤ (X.card : ℝ) * ((A - A).card : ℝ) := hcard1
    _ ≤ K ^ d * (K * (A.card : ℝ)) := by
        gcongr
    _ = K ^ (d + 1 : ℕ) * (A.card : ℝ) := by rw [pow_succ']; ring
    _ = K ^ ((d : ℝ) + 1) * (A.card : ℝ) := by
        rw [hpow_nat]; norm_cast
    _ = 1 * (K ^ ((d : ℝ) + 1) * (A.card : ℝ)) := by ring
    _ ≤ ((d : ℝ) + 1) * (K ^ ((d : ℝ) + 1) * (A.card : ℝ)) :=
        mul_le_mul_of_nonneg_right hd_le (by positivity)
    _ = ((d : ℝ) + 1) * K ^ ((d : ℝ) + 1) * (A.card : ℝ) := by ring


-- Draft for Part 2: Katz-Tao Lemma 2.4
-- Will be appended to PolyTest.lean after Part 1 passes.

private def toUnits {F : Type*} [Field F] [DecidableEq F]
    (A : Finset F) (h0 : (0 : F) ∉ A) : Finset Fˣ :=
  A.attach.image fun a => Units.mk0 a.1 (fun ha => h0 (ha ▸ a.2))

private lemma mem_toUnits {F : Type*} [Field F] [DecidableEq F]
    {A : Finset F} (h0 : (0 : F) ∉ A) {u : Fˣ} :
    u ∈ toUnits A h0 ↔ (u : F) ∈ A := by
  simp only [toUnits, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ha
  · intro hu
    refine ⟨(u : F), hu, ?_⟩
    ext; rfl

private lemma image_toUnits_val {F : Type*} [Field F] [DecidableEq F]
    (A : Finset F) (h0 : (0 : F) ∉ A) :
    (toUnits A h0).image (Units.val : Fˣ → F) = A := by
  ext x
  simp only [Finset.mem_image, mem_toUnits]
  constructor
  · rintro ⟨u, hu, rfl⟩; exact hu
  · intro hx
    have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
    exact ⟨Units.mk0 x hx0, hx, rfl⟩

private lemma card_toUnits {F : Type*} [Field F] [DecidableEq F]
    (A : Finset F) (h0 : (0 : F) ∉ A) :
    (toUnits A h0).card = A.card := by
  have hinj : Function.Injective (Units.val : Fˣ → F) := Units.ext
  rw [← Finset.card_image_of_injective (toUnits A h0) hinj, image_toUnits_val]

private lemma card_prodset_toUnits {F : Type*} [Field F] [DecidableEq F]
    (A B : Finset F) (hA0 : (0 : F) ∉ A) (hB0 : (0 : F) ∉ B) :
    (Specs.MainStatement.prodset (toUnits A hA0) (toUnits B hB0)).card =
      (Specs.MainStatement.prodset A B).card := by
  have hinj : Function.Injective (Units.val : Fˣ → F) := Units.ext
  rw [← Finset.card_image_of_injective _ hinj]
  congr 1
  ext x
  simp only [Finset.mem_image, Specs.MainStatement.prodset, Finset.mem_product, mem_toUnits]
  constructor
  · rintro ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
    exact ⟨((u : F), (v : F)), ⟨hu, hv⟩, rfl⟩
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    have ha0 : a ≠ 0 := fun h => hA0 (h ▸ ha)
    have hb0 : b ≠ 0 := fun h => hB0 (h ▸ hb)
    exact ⟨Units.mk0 a ha0 * Units.mk0 b hb0,
      ⟨(Units.mk0 a ha0, Units.mk0 b hb0), ⟨ha, hb⟩, rfl⟩, rfl⟩

private lemma iterSum_one {α : Type*} [AddCommMonoid α] [DecidableEq α] (A : Finset α) :
    Specs.CombinatoricsHelpers.iterSum A 1 = A := by
  simp only [Specs.CombinatoricsHelpers.iterSum, sumset_eq_add]
  ext x
  simp [Finset.mem_add]

private lemma iterProd_one {α : Type*} [CommMonoid α] [DecidableEq α] (A : Finset α) :
    Specs.CombinatoricsHelpers.iterProd A 1 = A := by
  simp only [Specs.CombinatoricsHelpers.iterProd, prodset_eq_mul]
  ext x
  simp [Finset.mem_mul]

private lemma exists_CD_add6 {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (A : Finset F) (K : ℝ) (c₀ C₀ : ℝ)
    (hbsg : ∀ {α β : Type} [DecidableEq α] [DecidableEq β]
      (A : Finset α) (B : Finset β) (G : Finset (α × β)) (K : ℝ),
      G ⊆ A ×ˢ B → A.Nonempty → B.Nonempty → 1 ≤ K →
      (G.card : ℝ) ≥ (A.card : ℝ) * (B.card : ℝ) / K →
      ∃ A' ⊆ A, ∃ B' ⊆ B, A'.Nonempty ∧ B'.Nonempty ∧
        (A'.card : ℝ) ≥ c₀ * K ^ (-C₀) * (A.card : ℝ) ∧
        (B'.card : ℝ) ≥ c₀ * K ^ (-C₀) * (B.card : ℝ) ∧
        ∀ a' ∈ A', ∀ b' ∈ B',
          (((B ×ˢ A).filter fun p => (a', p.1) ∈ G ∧ (p.2, p.1) ∈ G ∧ (p.2, b') ∈ G).card : ℝ) ≥
            c₀ * K ^ (-C₀) * (A.card : ℝ) * (B.card : ℝ))
    (hA : A.Nonempty) (hK : 1 ≤ K)
    (hsum : ((Specs.MainStatement.sumset A A).card : ℝ) ≤ K * (A.card : ℝ)) :
    ∃ C ⊆ A, ∃ D ⊆ A, C.Nonempty ∧ D.Nonempty ∧
      (C.card : ℝ) ≥ (c₀ * (2 : ℝ) ^ (-C₀)) * (A.card : ℝ) ∧
      (D.card : ℝ) ≥ (c₀ * (2 : ℝ) ^ (-C₀)) * (A.card : ℝ) ∧
      ∀ c ∈ C, ∀ d ∈ D,
        ((((A ×ˢ A) ×ˢ (A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun t =>
          (t.1.1 - t.1.2) - (t.2.1.1 - t.2.1.2) + (t.2.2.1 - t.2.2.2) = c - d).card : ℝ) ≥
          (c₀ * (2 : ℝ) ^ (-C₀ - 3)) * K ^ (-(6 : ℝ)) * (A.card : ℝ) ^ 5 := by
  have hKpos : (0 : ℝ) < K := lt_of_lt_of_le one_pos hK
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hPR := Impl.Combinatorics.SumsetFoundations.plunnecke_ruzsa_add A A K hA hA hsum 1 1
  have hsub_card : ((A - A).card : ℝ) ≤ K ^ 2 * (A.card : ℝ) := by
    rw [← sumset_neg_eq_sub]
    simpa [iterSum_one, show (1 + 1 : ℕ) = 2 by rfl] using hPR
  let r_sub : F → ℕ := fun s => ((A ×ˢ A).filter fun p => p.1 - p.2 = s).card
  have hfib_all : ∑ s ∈ A - A, r_sub s = A.card * A.card := by
    rw [← Finset.card_product A A]
    symm
    apply Finset.card_eq_sum_card_fiberwise
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
    exact Finset.mem_sub.mpr ⟨p.1, ha, p.2, hb, rfl⟩
  let S_pop : Finset F := (A - A).filter fun s => (A.card : ℝ) / (2 * K ^ 2) ≤ (r_sub s : ℝ)
  let G_add : Finset (F × F) := (A ×ˢ A).filter fun p => p.1 - p.2 ∈ S_pop
  have hG_fib : G_add.card = ∑ s ∈ S_pop, r_sub s := by
    have h1 : G_add.card = ∑ s ∈ S_pop, (G_add.filter fun p => p.1 - p.2 = s).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro p hp
      exact (Finset.mem_filter.mp hp).2
    rw [h1]
    refine Finset.sum_congr rfl fun s hs => ?_
    congr 1
    ext p
    simp only [G_add, Finset.mem_filter]
    exact ⟨fun ⟨⟨hp, _⟩, hpeq⟩ => ⟨hp, hpeq⟩, fun ⟨hp, hpeq⟩ => ⟨⟨hp, hpeq ▸ hs⟩, hpeq⟩⟩
  have hbad_sum : ∑ s ∈ (A - A) \ S_pop, (r_sub s : ℝ) ≤ (A.card : ℝ) ^ 2 / 2 := by
    have hle : ∀ s ∈ (A - A) \ S_pop, (r_sub s : ℝ) ≤ (A.card : ℝ) / (2 * K ^ 2) := by
      intro s hs
      rcases Finset.mem_sdiff.mp hs with ⟨hsA, hns⟩
      simp only [S_pop, Finset.mem_filter, not_and] at hns
      exact le_of_lt (lt_of_not_ge (hns hsA))
    calc ∑ s ∈ (A - A) \ S_pop, (r_sub s : ℝ)
        ≤ ∑ _ ∈ (A - A) \ S_pop, (A.card : ℝ) / (2 * K ^ 2) := Finset.sum_le_sum hle
      _ = (((A - A) \ S_pop).card : ℝ) * ((A.card : ℝ) / (2 * K ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((A - A).card : ℝ) * ((A.card : ℝ) / (2 * K ^ 2)) := by
          gcongr
          exact Finset.sdiff_subset
      _ ≤ (K ^ 2 * (A.card : ℝ)) * ((A.card : ℝ) / (2 * K ^ 2)) := by gcongr
      _ = (A.card : ℝ) ^ 2 / 2 := by field_simp; ring
  have hG_ge : (G_add.card : ℝ) ≥ (A.card : ℝ) * (A.card : ℝ) / 2 := by
    have hsplit : (A.card : ℝ) ^ 2 = (G_add.card : ℝ) + ∑ s ∈ (A - A) \ S_pop, (r_sub s : ℝ) := by
      have hnat : A.card * A.card = G_add.card + ∑ s ∈ (A - A) \ S_pop, r_sub s := by
        rw [← hfib_all, hG_fib]
        exact (Finset.sum_sdiff (Finset.filter_subset _ _)).symm.trans (add_comm _ _)
      have : ((A.card * A.card : ℕ) : ℝ) = (A.card : ℝ) ^ 2 := by push_cast; ring
      rw [← this]
      exact_mod_cast hnat
    linarith
  obtain ⟨C, hCA, D, hDA, hC_ne, hD_ne, hC_card, hD_card, hpaths⟩ :=
    hbsg A A G_add 2 (Finset.filter_subset _ _) hA hA (by norm_num) hG_ge
  refine ⟨C, hCA, D, hDA, hC_ne, hD_ne, hC_card, hD_card, fun c hc d hd => ?_⟩
  let P_good := (A ×ˢ A).filter fun p => (c, p.1) ∈ G_add ∧ (p.2, p.1) ∈ G_add ∧ (p.2, d) ∈ G_add
  have hP_card : (P_good.card : ℝ) ≥ c₀ * (2 : ℝ) ^ (-C₀) * (A.card : ℝ) * (A.card : ℝ) :=
    hpaths c hc d hd
  let F_q : F × F → Finset ((F × F) × (F × F) × (F × F)) := fun q =>
    ((A ×ˢ A).filter fun p₁ => p₁.1 - p₁.2 = c - q.1) ×ˢ
    ((A ×ˢ A).filter fun p₂ => p₂.1 - p₂.2 = q.2 - q.1) ×ˢ
    ((A ×ˢ A).filter fun p₃ => p₃.1 - p₃.2 = q.2 - d)
  have hdisj : ∀ q₁ ∈ P_good, ∀ q₂ ∈ P_good, q₁ ≠ q₂ → Disjoint (F_q q₁) (F_q q₂) := by
    intro q₁ _ q₂ _ hne
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    simp only [F_q, Finset.mem_product, Finset.mem_filter] at ht₁ ht₂
    have hq1 : c - q₁.1 = c - q₂.1 := ht₁.1.2.symm.trans ht₂.1.2
    have hq2 : q₁.2 - d = q₂.2 - d := ht₁.2.2.2.symm.trans ht₂.2.2.2
    have hf1 : q₁.1 = q₂.1 := sub_right_inj.mp hq1
    have hf2 : q₁.2 = q₂.2 := sub_left_inj.mp hq2
    exact hne (Prod.ext hf1 hf2)
  have hsub_triples : P_good.biUnion F_q ⊆
      ((A ×ˢ A) ×ˢ (A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun t =>
        (t.1.1 - t.1.2) - (t.2.1.1 - t.2.1.2) + (t.2.2.1 - t.2.2.2) = c - d := by
    intro t ht
    rcases Finset.mem_biUnion.mp ht with ⟨q, _, htf⟩
    simp only [F_q, Finset.mem_product, Finset.mem_filter] at htf ⊢
    refine ⟨⟨htf.1.1, htf.2.1.1, htf.2.2.1⟩, ?_⟩
    rw [htf.1.2, htf.2.1.2, htf.2.2.2]
    ring
  have hFq_card : ∀ q ∈ P_good,
      ((F_q q).card : ℝ) ≥ ((A.card : ℝ) / (2 * K ^ 2)) ^ 3 := by
    intro q hq
    have hq' := (Finset.mem_filter.mp hq).2
    have hm1 : c - q.1 ∈ S_pop := (Finset.mem_filter.mp hq'.1).2
    have hm2 : q.2 - q.1 ∈ S_pop := (Finset.mem_filter.mp hq'.2.1).2
    have hm3 : q.2 - d ∈ S_pop := (Finset.mem_filter.mp hq'.2.2).2
    have hr1 : (A.card : ℝ) / (2 * K ^ 2) ≤ (r_sub (c - q.1) : ℝ) := (Finset.mem_filter.mp hm1).2
    have hr2 : (A.card : ℝ) / (2 * K ^ 2) ≤ (r_sub (q.2 - q.1) : ℝ) := (Finset.mem_filter.mp hm2).2
    have hr3 : (A.card : ℝ) / (2 * K ^ 2) ≤ (r_sub (q.2 - d) : ℝ) := (Finset.mem_filter.mp hm3).2
    have hcard_eq : (F_q q).card = r_sub (c - q.1) * (r_sub (q.2 - q.1) * r_sub (q.2 - d)) := by
      simp only [F_q, r_sub, Finset.card_product]
    have hcast : ((F_q q).card : ℝ) =
        (r_sub (c - q.1) : ℝ) * ((r_sub (q.2 - q.1) : ℝ) * (r_sub (q.2 - d) : ℝ)) := by
      exact_mod_cast hcard_eq
    rw [hcast]
    have hnn : (0 : ℝ) ≤ (A.card : ℝ) / (2 * K ^ 2) := by positivity
    calc ((A.card : ℝ) / (2 * K ^ 2)) ^ 3
        = ((A.card : ℝ) / (2 * K ^ 2)) * (((A.card : ℝ) / (2 * K ^ 2)) * ((A.card : ℝ) / (2 * K ^ 2))) := by ring
      _ ≤ (r_sub (c - q.1) : ℝ) * ((r_sub (q.2 - q.1) : ℝ) * (r_sub (q.2 - d) : ℝ)) :=
          mul_le_mul hr1 (mul_le_mul hr2 hr3 hnn (by positivity)) (by positivity) (by positivity)
  have hsum_biUnion : ((P_good.biUnion F_q).card : ℝ) ≥
      (P_good.card : ℝ) * ((A.card : ℝ) / (2 * K ^ 2)) ^ 3 := by
    rw [Finset.card_biUnion hdisj]
    push_cast
    calc (P_good.card : ℝ) * ((A.card : ℝ) / (2 * K ^ 2)) ^ 3
        = ∑ _ ∈ P_good, ((A.card : ℝ) / (2 * K ^ 2)) ^ 3 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ q ∈ P_good, ((F_q q).card : ℝ) := Finset.sum_le_sum hFq_card
  have hrpow2 : (2 : ℝ) ^ (-C₀ - 3) = (2 : ℝ) ^ (-C₀) / 8 := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num)]
    have h23 : (2 : ℝ) ^ (-(3 : ℝ)) = 1 / 8 := by
      rw [Real.rpow_neg (by norm_num)]
      norm_num
    rw [h23]; ring
  have hrpowK : K ^ (-(6 : ℝ)) = (K ^ 2)⁻¹ ^ 3 := by
    rw [Real.rpow_neg hKpos.le]
    have h6 : K ^ (6 : ℝ) = K ^ (6 : ℕ) := by norm_cast
    rw [h6]
    ring
  calc (c₀ * (2 : ℝ) ^ (-C₀ - 3)) * K ^ (-(6 : ℝ)) * (A.card : ℝ) ^ 5
      = (c₀ * (2 : ℝ) ^ (-C₀) * (A.card : ℝ) * (A.card : ℝ)) *
          ((A.card : ℝ) / (2 * K ^ 2)) ^ 3 := by
          rw [hrpow2, hrpowK]; ring
    _ ≤ (P_good.card : ℝ) * ((A.card : ℝ) / (2 * K ^ 2)) ^ 3 := by gcongr
    _ ≤ ((P_good.biUnion F_q).card : ℝ) := hsum_biUnion
    _ ≤ _ := Nat.cast_le.mpr (Finset.card_le_card hsub_triples)

private lemma exists_W_mul_bound {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (A C D : Finset F) (K c₁ : ℝ)
    (hA : A.Nonempty) (h0 : (0 : F) ∉ A) (hK : 1 ≤ K) (hc₁ : 0 < c₁)
    (hprod : ((Specs.MainStatement.prodset A A).card : ℝ) ≤ K * (A.card : ℝ))
    (hrep : ∀ c ∈ C, ∀ d ∈ D,
      ((((A ×ˢ A) ×ˢ (A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun t =>
        (t.1.1 - t.1.2) - (t.2.1.1 - t.2.1.2) + (t.2.2.1 - t.2.2.2) = c - d).card : ℝ) ≥
        c₁ * K ^ (-(6 : ℝ)) * (A.card : ℝ) ^ 5) :
    let R₃₂ : Finset F := ((A ×ˢ A ×ˢ A) ×ˢ (A ×ˢ A)).image fun p =>
      (p.1.1 * p.1.2.1 * p.1.2.2) * (p.2.1 * p.2.2)⁻¹
    let W : Finset F := ((C - D) ×ˢ R₃₂).image fun p => p.1 * p.2
    (W.card : ℝ) ≤ c₁⁻¹ * K ^ (42 : ℝ) * (A.card : ℝ) := by
  intro R₃₂ W
  have hKpos : (0 : ℝ) < K := lt_of_lt_of_le one_pos hK
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  let Au := toUnits A h0
  have hAu_ne : Au.Nonempty := by
    rcases hA with ⟨a, ha⟩
    have ha0 : a ≠ 0 := fun h => h0 (h ▸ ha)
    exact ⟨Units.mk0 a ha0, (mem_toUnits h0).mpr ha⟩
  have hAu_card : Au.card = A.card := card_toUnits A h0
  have hAu_prod : ((Specs.MainStatement.prodset Au Au).card : ℝ) ≤ K * (Au.card : ℝ) := by
    rw [card_prodset_toUnits A A h0 h0, hAu_card]
    exact hprod
  have hPR :=
    Impl.Combinatorics.SumsetFoundations.plunnecke_ruzsa_mul Au Au K hAu_ne hAu_ne hAu_prod 4 2
  let Su := Specs.MainStatement.prodset
    (Specs.CombinatoricsHelpers.iterProd Au 4)
    ((Specs.CombinatoricsHelpers.iterProd Au 2).image (·⁻¹))
  let S : Finset F := Su.image (Units.val : Fˣ → F)
  have hS_card : (S.card : ℝ) ≤ K ^ 6 * (A.card : ℝ) := by
    have h1 : (S.card : ℝ) ≤ (Su.card : ℝ) := Nat.cast_le.mpr Finset.card_image_le
    calc (S.card : ℝ) ≤ (Su.card : ℝ) := h1
      _ ≤ K ^ (4 + 2 : ℕ) * (Au.card : ℝ) := hPR
      _ = K ^ 6 * (A.card : ℝ) := by rw [hAu_card]
  have hmem_S : ∀ a ∈ A, ∀ r ∈ R₃₂, a * r ∈ S := by
    intro a ha r hr
    rcases Finset.mem_image.mp hr with ⟨⟨⟨u₁, u₂, u₃⟩, ⟨v₁, v₂⟩⟩, hmem, rfl⟩
    rcases Finset.mem_product.mp hmem with ⟨hu, hv⟩
    rcases Finset.mem_product.mp hu with ⟨hu₁, hu23⟩
    rcases Finset.mem_product.mp hu23 with ⟨hu₂, hu₃⟩
    rcases Finset.mem_product.mp hv with ⟨hv₁, hv₂⟩
    have ha0 : a ≠ 0 := fun h => h0 (h ▸ ha)
    have hu₁0 : u₁ ≠ 0 := fun h => h0 (h ▸ hu₁)
    have hu₂0 : u₂ ≠ 0 := fun h => h0 (h ▸ hu₂)
    have hu₃0 : u₃ ≠ 0 := fun h => h0 (h ▸ hu₃)
    have hv₁0 : v₁ ≠ 0 := fun h => h0 (h ▸ hv₁)
    have hv₂0 : v₂ ≠ 0 := fun h => h0 (h ▸ hv₂)
    let ua := Units.mk0 a ha0
    let uu₁ := Units.mk0 u₁ hu₁0
    let uu₂ := Units.mk0 u₂ hu₂0
    let uu₃ := Units.mk0 u₃ hu₃0
    let uv₁ := Units.mk0 v₁ hv₁0
    let uv₂ := Units.mk0 v₂ hv₂0
    have hua : ua ∈ Au := (mem_toUnits h0).mpr ha
    have huu₁ : uu₁ ∈ Au := (mem_toUnits h0).mpr hu₁
    have huu₂ : uu₂ ∈ Au := (mem_toUnits h0).mpr hu₂
    have huu₃ : uu₃ ∈ Au := (mem_toUnits h0).mpr hu₃
    have huv₁ : uv₁ ∈ Au := (mem_toUnits h0).mpr hv₁
    have huv₂ : uv₂ ∈ Au := (mem_toUnits h0).mpr hv₂
    have hnum : (1 * ua * uu₁ * uu₂ * uu₃) ∈ Specs.CombinatoricsHelpers.iterProd Au 4 := by
      simp only [Specs.CombinatoricsHelpers.iterProd, prodset_eq_mul]
      exact Finset.mem_mul.mpr ⟨_, Finset.mem_mul.mpr ⟨_, Finset.mem_mul.mpr
        ⟨_, Finset.mem_mul.mpr ⟨1, Finset.mem_singleton_self 1, ua, hua, rfl⟩,
          uu₁, huu₁, rfl⟩, uu₂, huu₂, rfl⟩, uu₃, huu₃, rfl⟩
    have hden : (1 * uv₁ * uv₂) ∈ Specs.CombinatoricsHelpers.iterProd Au 2 := by
      simp only [Specs.CombinatoricsHelpers.iterProd, prodset_eq_mul]
      exact Finset.mem_mul.mpr ⟨_, Finset.mem_mul.mpr
        ⟨1, Finset.mem_singleton_self 1, uv₁, huv₁, rfl⟩, uv₂, huv₂, rfl⟩
    have hprod_mem : (1 * ua * uu₁ * uu₂ * uu₃) * (1 * uv₁ * uv₂)⁻¹ ∈ Su := by
      dsimp only [Su]
      rw [prodset_inv_eq_div]
      exact Finset.mem_div.mpr ⟨_, hnum, _, hden, div_eq_mul_inv _ _⟩
    refine Finset.mem_image.mpr ⟨_, hprod_mem, ?_⟩
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_one, one_mul,
      Units.val_mk0, ua, uu₁, uu₂, uu₃, uv₁, uv₂]
    ring
  let F_W : F → Finset ((F × F) × (F × F) × (F × F)) := fun w =>
    ((S ×ˢ S) ×ˢ (S ×ˢ S) ×ˢ (S ×ˢ S)).filter fun t =>
      (t.1.1 - t.1.2) - (t.2.1.1 - t.2.1.2) + (t.2.2.1 - t.2.2.2) = w
  have hFW_ge : ∀ w ∈ W, ((F_W w).card : ℝ) ≥ c₁ * K ^ (-(6 : ℝ)) * (A.card : ℝ) ^ 5 := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨⟨z, r⟩, hzr, rfl⟩
    rcases Finset.mem_product.mp hzr with ⟨hz, hr⟩
    rcases Finset.mem_sub.mp hz with ⟨c, hc, d, hd, rfl⟩
    have hr0 : r ≠ 0 := by
      rcases Finset.mem_image.mp hr with ⟨⟨⟨u₁, u₂, u₃⟩, ⟨v₁, v₂⟩⟩, hmem, rfl⟩
      rcases Finset.mem_product.mp hmem with ⟨hu, hv⟩
      rcases Finset.mem_product.mp hu with ⟨hu₁, hu23⟩
      rcases Finset.mem_product.mp hu23 with ⟨hu₂, hu₃⟩
      rcases Finset.mem_product.mp hv with ⟨hv₁, hv₂⟩
      have h1 : u₁ ≠ 0 := fun h => h0 (h ▸ hu₁)
      have h2 : u₂ ≠ 0 := fun h => h0 (h ▸ hu₂)
      have h3 : u₃ ≠ 0 := fun h => h0 (h ▸ hu₃)
      have h4 : v₁ ≠ 0 := fun h => h0 (h ▸ hv₁)
      have h5 : v₂ ≠ 0 := fun h => h0 (h ▸ hv₂)
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) (inv_ne_zero (mul_ne_zero h4 h5))
    let Sol := ((A ×ˢ A) ×ˢ (A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun t =>
      (t.1.1 - t.1.2) - (t.2.1.1 - t.2.1.2) + (t.2.2.1 - t.2.2.2) = c - d
    let mapR : (F × F) × (F × F) × (F × F) → (F × F) × (F × F) × (F × F) := fun t =>
      ((t.1.1 * r, t.1.2 * r), (t.2.1.1 * r, t.2.1.2 * r), (t.2.2.1 * r, t.2.2.2 * r))
    have hinj : Function.Injective mapR := by
      intro t₁ t₂ heq
      have h11 : t₁.1.1 * r = t₂.1.1 * r := congrArg (fun x => x.1.1) heq
      have h12 : t₁.1.2 * r = t₂.1.2 * r := congrArg (fun x => x.1.2) heq
      have h21 : t₁.2.1.1 * r = t₂.2.1.1 * r := congrArg (fun x => x.2.1.1) heq
      have h22 : t₁.2.1.2 * r = t₂.2.1.2 * r := congrArg (fun x => x.2.1.2) heq
      have h31 : t₁.2.2.1 * r = t₂.2.2.1 * r := congrArg (fun x => x.2.2.1) heq
      have h32 : t₁.2.2.2 * r = t₂.2.2.2 * r := congrArg (fun x => x.2.2.2) heq
      exact Prod.ext (Prod.ext (mul_right_cancel₀ hr0 h11) (mul_right_cancel₀ hr0 h12))
        (Prod.ext (Prod.ext (mul_right_cancel₀ hr0 h21) (mul_right_cancel₀ hr0 h22))
          (Prod.ext (mul_right_cancel₀ hr0 h31) (mul_right_cancel₀ hr0 h32)))
    have hmap_sub : Sol.image mapR ⊆ F_W ((c - d) * r) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
      rcases Finset.mem_filter.mp ht with ⟨htA, hteq⟩
      rcases Finset.mem_product.mp htA with ⟨hp1, hp23⟩
      rcases Finset.mem_product.mp hp23 with ⟨hp2, hp3⟩
      rcases Finset.mem_product.mp hp1 with ⟨h11, h12⟩
      rcases Finset.mem_product.mp hp2 with ⟨h21, h22⟩
      rcases Finset.mem_product.mp hp3 with ⟨h31, h32⟩
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · exact Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨hmem_S _ h11 _ hr, hmem_S _ h12 _ hr⟩,
           Finset.mem_product.mpr
            ⟨Finset.mem_product.mpr ⟨hmem_S _ h21 _ hr, hmem_S _ h22 _ hr⟩,
             Finset.mem_product.mpr ⟨hmem_S _ h31 _ hr, hmem_S _ h32 _ hr⟩⟩⟩
      · calc (t.1.1 * r - t.1.2 * r) - (t.2.1.1 * r - t.2.1.2 * r) + (t.2.2.1 * r - t.2.2.2 * r)
            = ((t.1.1 - t.1.2) - (t.2.1.1 - t.2.1.2) + (t.2.2.1 - t.2.2.2)) * r := by ring
          _ = (c - d) * r := by rw [hteq]
    have hcard_le : Sol.card ≤ (F_W ((c - d) * r)).card := by
      rw [← Finset.card_image_of_injective Sol hinj]
      exact Finset.card_le_card hmap_sub
    exact (hrep c hc d hd).trans (Nat.cast_le.mpr hcard_le)
  have hdisj : ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → Disjoint (F_W w₁) (F_W w₂) := by
    intro w₁ _ w₂ _ hne
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    exact hne ((Finset.mem_filter.mp ht₁).2.symm.trans (Finset.mem_filter.mp ht₂).2)
  have hbi_sub : W.biUnion F_W ⊆ (S ×ˢ S) ×ˢ (S ×ˢ S) ×ˢ (S ×ˢ S) := by
    intro t ht
    rcases Finset.mem_biUnion.mp ht with ⟨w, _, htw⟩
    exact (Finset.mem_filter.mp htw).1
  have htotal : (W.card : ℝ) * (c₁ * K ^ (-(6 : ℝ)) * (A.card : ℝ) ^ 5) ≤ (S.card : ℝ) ^ 6 := by
    have h1 : (W.card : ℝ) * (c₁ * K ^ (-(6 : ℝ)) * (A.card : ℝ) ^ 5) ≤
        ((W.biUnion F_W).card : ℝ) := by
      rw [Finset.card_biUnion hdisj]
      push_cast
      calc (W.card : ℝ) * (c₁ * K ^ (-(6 : ℝ)) * (A.card : ℝ) ^ 5)
          = ∑ _ ∈ W, c₁ * K ^ (-(6 : ℝ)) * (A.card : ℝ) ^ 5 := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ w ∈ W, ((F_W w).card : ℝ) := Finset.sum_le_sum hFW_ge
    have h2 : ((W.biUnion F_W).card : ℝ) ≤ (S.card : ℝ) ^ 6 := by
      have hnat : (W.biUnion F_W).card ≤ S.card ^ 6 := by
        calc (W.biUnion F_W).card
            ≤ ((S ×ˢ S) ×ˢ (S ×ˢ S) ×ˢ (S ×ˢ S)).card := Finset.card_le_card hbi_sub
          _ = S.card ^ 6 := by simp only [Finset.card_product]; ring
      exact_mod_cast hnat
    exact h1.trans h2
  have hS6 : (S.card : ℝ) ^ 6 ≤ (K ^ 6 * (A.card : ℝ)) ^ 6 := by
    gcongr
  have hden_pos : 0 < c₁ * K ^ (-(6 : ℝ)) * (A.card : ℝ) ^ 5 := by positivity
  have hrpow6 : K ^ (-(6 : ℝ)) = (K ^ 6)⁻¹ := by
    rw [Real.rpow_neg hKpos.le]
    congr 1; norm_cast
  have hrpow42 : K ^ (42 : ℝ) = K ^ (42 : ℕ) := by norm_cast
  calc (W.card : ℝ)
      ≤ ((K ^ 6 * (A.card : ℝ)) ^ 6) / (c₁ * K ^ (-(6 : ℝ)) * (A.card : ℝ) ^ 5) :=
          (le_div_iff₀ hden_pos).mpr (htotal.trans hS6)
    _ = c₁⁻¹ * K ^ (42 : ℝ) * (A.card : ℝ) := by
        rw [hrpow6, hrpow42]
        field_simp
        ring

private lemma exists_CD'_mul6 {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (A C D : Finset F) (K c₂ : ℝ) (c₀ C₀ : ℝ)
    (hc₂ : 0 < c₂)
    (hbsg : ∀ {α β : Type} [DecidableEq α] [DecidableEq β]
      (A : Finset α) (B : Finset β) (G : Finset (α × β)) (K : ℝ),
      G ⊆ A ×ˢ B → A.Nonempty → B.Nonempty → 1 ≤ K →
      (G.card : ℝ) ≥ (A.card : ℝ) * (B.card : ℝ) / K →
      ∃ A' ⊆ A, ∃ B' ⊆ B, A'.Nonempty ∧ B'.Nonempty ∧
        (A'.card : ℝ) ≥ c₀ * K ^ (-C₀) * (A.card : ℝ) ∧
        (B'.card : ℝ) ≥ c₀ * K ^ (-C₀) * (B.card : ℝ) ∧
        ∀ a' ∈ A', ∀ b' ∈ B',
          (((B ×ˢ A).filter fun p => (a', p.1) ∈ G ∧ (p.2, p.1) ∈ G ∧ (p.2, b') ∈ G).card : ℝ) ≥
            c₀ * K ^ (-C₀) * (A.card : ℝ) * (B.card : ℝ))
    (hc₂_eq : c₂ = c₀ * (2 : ℝ) ^ (-C₀))
    (hA : A.Nonempty) (h0 : (0 : F) ∉ A) (hK : 1 ≤ K)
    (hCA : C ⊆ A) (hDA : D ⊆ A) (hC_ne : C.Nonempty) (hD_ne : D.Nonempty)
    (hC_card : (C.card : ℝ) ≥ c₂ * (A.card : ℝ))
    (hD_card : (D.card : ℝ) ≥ c₂ * (A.card : ℝ))
    (hprod : ((Specs.MainStatement.prodset A A).card : ℝ) ≤ K * (A.card : ℝ)) :
    ∃ C' ⊆ C, ∃ D' ⊆ D, C'.Nonempty ∧ D'.Nonempty ∧
      (C'.card : ℝ) ≥ c₂ ^ 2 * (A.card : ℝ) ∧
      (D'.card : ℝ) ≥ c₂ ^ 2 * (A.card : ℝ) ∧
      ∀ c ∈ C', ∀ d ∈ D',
        ((((C ×ˢ D) ×ˢ (C ×ˢ D) ×ˢ (C ×ˢ D)).filter fun t =>
          (t.1.1 * t.1.2 * t.2.2.1 * t.2.2.2) * (t.2.1.1 * t.2.1.2)⁻¹ = c * d).card : ℝ) ≥
          (c₂ ^ 9 / 8) * K ^ (-(3 : ℝ)) * (A.card : ℝ) ^ 5 := by
  have hKpos : (0 : ℝ) < K := lt_of_lt_of_le one_pos hK
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hCD_sub : C * D ⊆ A * A := by
    intro x hx
    rcases Finset.mem_mul.mp hx with ⟨c, hc, d, hd, rfl⟩
    exact Finset.mem_mul.mpr ⟨c, hCA hc, d, hDA hd, rfl⟩
  have hCD_card : ((C * D).card : ℝ) ≤ K * (A.card : ℝ) := by
    rw [← prodset_eq_mul] at hCD_sub ⊢
    exact (Nat.cast_le.mpr (Finset.card_le_card hCD_sub)).trans hprod
  let r_mul : F → ℕ := fun p => ((C ×ˢ D).filter fun q => q.1 * q.2 = p).card
  have hfib_all : ∑ p ∈ C * D, r_mul p = C.card * D.card := by
    rw [← Finset.card_product C D]
    symm
    apply Finset.card_eq_sum_card_fiberwise
    intro q hq
    rcases Finset.mem_product.mp hq with ⟨hc, hd⟩
    exact Finset.mem_mul.mpr ⟨q.1, hc, q.2, hd, rfl⟩
  let thresh : ℝ := ((C.card : ℝ) * (D.card : ℝ)) / (2 * K * (A.card : ℝ))
  let P_pop : Finset F := (C * D).filter fun p => thresh ≤ (r_mul p : ℝ)
  let G_mul : Finset (F × F) := (C ×ˢ D).filter fun q => q.1 * q.2 ∈ P_pop
  have hG_fib : G_mul.card = ∑ p ∈ P_pop, r_mul p := by
    have h1 : G_mul.card = ∑ p ∈ P_pop, (G_mul.filter fun q => q.1 * q.2 = p).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro q hq
      exact (Finset.mem_filter.mp hq).2
    rw [h1]
    refine Finset.sum_congr rfl fun p hp => ?_
    congr 1
    ext q
    simp only [G_mul, Finset.mem_filter]
    exact ⟨fun ⟨⟨hq, _⟩, hqeq⟩ => ⟨hq, hqeq⟩, fun ⟨hq, hqeq⟩ => ⟨⟨hq, hqeq ▸ hp⟩, hqeq⟩⟩
  have hbad_sum : ∑ p ∈ (C * D) \ P_pop, (r_mul p : ℝ) ≤ (C.card : ℝ) * (D.card : ℝ) / 2 := by
    have hle : ∀ p ∈ (C * D) \ P_pop, (r_mul p : ℝ) ≤ thresh := by
      intro p hp
      rcases Finset.mem_sdiff.mp hp with ⟨hpCD, hnp⟩
      simp only [P_pop, Finset.mem_filter, not_and] at hnp
      exact le_of_lt (lt_of_not_ge (hnp hpCD))
    calc ∑ p ∈ (C * D) \ P_pop, (r_mul p : ℝ)
        ≤ ∑ _ ∈ (C * D) \ P_pop, thresh := Finset.sum_le_sum hle
      _ = (((C * D) \ P_pop).card : ℝ) * thresh := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((C * D).card : ℝ) * thresh := by
          gcongr
          · exact Finset.sdiff_subset
      _ ≤ (K * (A.card : ℝ)) * thresh := by gcongr
      _ = (C.card : ℝ) * (D.card : ℝ) / 2 := by
          dsimp [thresh]; field_simp; ring
  have hG_ge : (G_mul.card : ℝ) ≥ (C.card : ℝ) * (D.card : ℝ) / 2 := by
    have hsplit : (C.card : ℝ) * (D.card : ℝ) =
        (G_mul.card : ℝ) + ∑ p ∈ (C * D) \ P_pop, (r_mul p : ℝ) := by
      have hnat : C.card * D.card = G_mul.card + ∑ p ∈ (C * D) \ P_pop, r_mul p := by
        rw [← hfib_all, hG_fib]
        exact (Finset.sum_sdiff (Finset.filter_subset _ _)).symm.trans (add_comm _ _)
      exact_mod_cast hnat
    linarith
  obtain ⟨C', hC'C, D', hD'D, hC'_ne, hD'_ne, hC'_card, hD'_card, hpaths⟩ :=
    hbsg C D G_mul 2 (Finset.filter_subset _ _) hC_ne hD_ne (by norm_num) hG_ge
  have hC'_ge : (C'.card : ℝ) ≥ c₂ ^ 2 * (A.card : ℝ) := by
    rw [← hc₂_eq] at hC'_card
    calc c₂ ^ 2 * (A.card : ℝ) = c₂ * (c₂ * (A.card : ℝ)) := by ring
      _ ≤ c₂ * (C.card : ℝ) := by gcongr
      _ ≤ (C'.card : ℝ) := hC'_card
  have hD'_ge : (D'.card : ℝ) ≥ c₂ ^ 2 * (A.card : ℝ) := by
    rw [← hc₂_eq] at hD'_card
    calc c₂ ^ 2 * (A.card : ℝ) = c₂ * (c₂ * (A.card : ℝ)) := by ring
      _ ≤ c₂ * (D.card : ℝ) := by gcongr
      _ ≤ (D'.card : ℝ) := hD'_card
  refine ⟨C', hC'C, D', hD'D, hC'_ne, hD'_ne, hC'_ge, hD'_ge, fun c hc d hd => ?_⟩
  have hc0 : c ≠ 0 := fun h => h0 (h ▸ hCA (hC'C hc))
  have hd0 : d ≠ 0 := fun h => h0 (h ▸ hDA (hD'D hd))
  let P_mul := (D ×ˢ C).filter fun q => (c, q.1) ∈ G_mul ∧ (q.2, q.1) ∈ G_mul ∧ (q.2, d) ∈ G_mul
  have hP_card : (P_mul.card : ℝ) ≥ c₂ ^ 3 * (A.card : ℝ) ^ 2 := by
    have hp := hpaths c hc d hd
    rw [← hc₂_eq] at hp
    calc c₂ ^ 3 * (A.card : ℝ) ^ 2
        = c₂ * (c₂ * (A.card : ℝ)) * (c₂ * (A.card : ℝ)) := by ring
      _ ≤ c₂ * (C.card : ℝ) * (D.card : ℝ) := by gcongr
      _ ≤ (P_mul.card : ℝ) := hp
  let F_mul : F × F → Finset ((F × F) × (F × F) × (F × F)) := fun q =>
    ((C ×ˢ D).filter fun p₁ => p₁.1 * p₁.2 = c * q.1) ×ˢ
    ((C ×ˢ D).filter fun p₂ => p₂.1 * p₂.2 = q.2 * q.1) ×ˢ
    ((C ×ˢ D).filter fun p₃ => p₃.1 * p₃.2 = q.2 * d)
  have hdisj : ∀ q₁ ∈ P_mul, ∀ q₂ ∈ P_mul, q₁ ≠ q₂ → Disjoint (F_mul q₁) (F_mul q₂) := by
    intro q₁ _ q₂ _ hne
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    simp only [F_mul, Finset.mem_product, Finset.mem_filter] at ht₁ ht₂
    have hq1 : c * q₁.1 = c * q₂.1 := ht₁.1.2.symm.trans ht₂.1.2
    have hq2 : q₁.2 * d = q₂.2 * d := ht₁.2.2.2.symm.trans ht₂.2.2.2
    exact hne (Prod.ext (mul_left_cancel₀ hc0 hq1) (mul_right_cancel₀ hd0 hq2))
  have hsub_triples : P_mul.biUnion F_mul ⊆
      ((C ×ˢ D) ×ˢ (C ×ˢ D) ×ˢ (C ×ˢ D)).filter fun t =>
        (t.1.1 * t.1.2 * t.2.2.1 * t.2.2.2) * (t.2.1.1 * t.2.1.2)⁻¹ = c * d := by
    intro t ht
    rcases Finset.mem_biUnion.mp ht with ⟨q, hq, htf⟩
    have hqCD := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
    have hq10 : q.1 ≠ 0 := fun h => h0 (h ▸ hDA hqCD.1)
    have hq20 : q.2 ≠ 0 := fun h => h0 (h ▸ hCA hqCD.2)
    simp only [F_mul, Finset.mem_product, Finset.mem_filter] at htf ⊢
    refine ⟨⟨htf.1.1, htf.2.1.1, htf.2.2.1⟩, ?_⟩
    rw [mul_assoc (t.1.1 * t.1.2), htf.1.2, htf.2.1.2, htf.2.2.2]
    field_simp
    ring
  have hthresh_ge : thresh ≥ (c₂ ^ 2 / 2) * K⁻¹ * (A.card : ℝ) := by
    dsimp [thresh]
    have h1 : (c₂ * (A.card : ℝ)) * (c₂ * (A.card : ℝ)) ≤ (C.card : ℝ) * (D.card : ℝ) := by
      gcongr
    have h2 : (c₂ ^ 2 / 2) * K⁻¹ * (A.card : ℝ) =
        ((c₂ * (A.card : ℝ)) * (c₂ * (A.card : ℝ))) / (2 * K * (A.card : ℝ)) := by
      field_simp; ring
    rw [h2]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  have hFq_card : ∀ q ∈ P_mul,
      ((F_mul q).card : ℝ) ≥ ((c₂ ^ 2 / 2) * K⁻¹ * (A.card : ℝ)) ^ 3 := by
    intro q hq
    have hq' := (Finset.mem_filter.mp hq).2
    have hm1 : c * q.1 ∈ P_pop := (Finset.mem_filter.mp hq'.1).2
    have hm2 : q.2 * q.1 ∈ P_pop := (Finset.mem_filter.mp hq'.2.1).2
    have hm3 : q.2 * d ∈ P_pop := (Finset.mem_filter.mp hq'.2.2).2
    have hr1 : thresh ≤ (r_mul (c * q.1) : ℝ) := (Finset.mem_filter.mp hm1).2
    have hr2 : thresh ≤ (r_mul (q.2 * q.1) : ℝ) := (Finset.mem_filter.mp hm2).2
    have hr3 : thresh ≤ (r_mul (q.2 * d) : ℝ) := (Finset.mem_filter.mp hm3).2
    have hcard_eq : (F_mul q).card = r_mul (c * q.1) * (r_mul (q.2 * q.1) * r_mul (q.2 * d)) := by
      simp only [F_mul, r_mul, Finset.card_product]
    have hcast : ((F_mul q).card : ℝ) =
        (r_mul (c * q.1) : ℝ) * ((r_mul (q.2 * q.1) : ℝ) * (r_mul (q.2 * d) : ℝ)) := by
      exact_mod_cast hcard_eq
    rw [hcast]
    have h1 := hthresh_ge.trans hr1
    have h2 := hthresh_ge.trans hr2
    have h3 := hthresh_ge.trans hr3
    have hnn : 0 ≤ (c₂ ^ 2 / 2) * K⁻¹ * (A.card : ℝ) := by positivity
    calc ((c₂ ^ 2 / 2) * K⁻¹ * (A.card : ℝ)) ^ 3
        = ((c₂ ^ 2 / 2) * K⁻¹ * (A.card : ℝ)) *
            (((c₂ ^ 2 / 2) * K⁻¹ * (A.card : ℝ)) * ((c₂ ^ 2 / 2) * K⁻¹ * (A.card : ℝ))) := by ring
      _ ≤ (r_mul (c * q.1) : ℝ) * ((r_mul (q.2 * q.1) : ℝ) * (r_mul (q.2 * d) : ℝ)) :=
          mul_le_mul h1
            (mul_le_mul h2 h3 hnn (Nat.cast_nonneg (α := ℝ) _))
            (mul_nonneg hnn hnn) (Nat.cast_nonneg (α := ℝ) _)
  have hsum_biUnion : ((P_mul.biUnion F_mul).card : ℝ) ≥
      (P_mul.card : ℝ) * ((c₂ ^ 2 / 2) * K⁻¹ * (A.card : ℝ)) ^ 3 := by
    rw [Finset.card_biUnion hdisj]
    push_cast
    calc (P_mul.card : ℝ) * ((c₂ ^ 2 / 2) * K⁻¹ * (A.card : ℝ)) ^ 3
        = ∑ _ ∈ P_mul, ((c₂ ^ 2 / 2) * K⁻¹ * (A.card : ℝ)) ^ 3 := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ q ∈ P_mul, ((F_mul q).card : ℝ) := Finset.sum_le_sum hFq_card
  have hrpow3 : K ^ (-(3 : ℝ)) = (K⁻¹) ^ 3 := by
    rw [Real.rpow_neg hKpos.le]
    have h3 : K ^ (3 : ℝ) = K ^ (3 : ℕ) := by norm_cast
    rw [h3]; ring
  calc (c₂ ^ 9 / 8) * K ^ (-(3 : ℝ)) * (A.card : ℝ) ^ 5
      = (c₂ ^ 3 * (A.card : ℝ) ^ 2) * ((c₂ ^ 2 / 2) * K⁻¹ * (A.card : ℝ)) ^ 3 := by
          rw [hrpow3]; ring
    _ ≤ (P_mul.card : ℝ) * ((c₂ ^ 2 / 2) * K⁻¹ * (A.card : ℝ)) ^ 3 := by gcongr
    _ ≤ ((P_mul.biUnion F_mul).card : ℝ) := hsum_biUnion
    _ ≤ _ := Nat.cast_le.mpr (Finset.card_le_card hsub_triples)

private lemma prod_sub_prod_bound {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (A C D C' D' : Finset F) (K C_W c₃ : ℝ)
    (hA : A.Nonempty) (h0 : (0 : F) ∉ A) (hK : 1 ≤ K) (hc₃ : 0 < c₃)
    (hCA : C ⊆ A) (hDA : D ⊆ A) (hC_ne : C.Nonempty) (hD_ne : D.Nonempty)
    (hC'C : C' ⊆ C) (hD'D : D' ⊆ D)
    (hW_bound :
      let R₃₂ : Finset F := ((A ×ˢ A ×ˢ A) ×ˢ (A ×ˢ A)).image fun p =>
        (p.1.1 * p.1.2.1 * p.1.2.2) * (p.2.1 * p.2.2)⁻¹
      let W : Finset F := ((C - D) ×ˢ R₃₂).image fun p => p.1 * p.2
      (W.card : ℝ) ≤ C_W * K ^ (42 : ℝ) * (A.card : ℝ))
    (hrep_mul : ∀ c ∈ C', ∀ d ∈ D',
      ((((C ×ˢ D) ×ˢ (C ×ˢ D) ×ˢ (C ×ˢ D)).filter fun t =>
        (t.1.1 * t.1.2 * t.2.2.1 * t.2.2.2) * (t.2.1.1 * t.2.1.2)⁻¹ = c * d).card : ℝ) ≥
        c₃ * K ^ (-(3 : ℝ)) * (A.card : ℝ) ^ 5) :
    ((C' * D' - C' * D').card : ℝ) ≤ (C_W ^ 4 / c₃) * K ^ (171 : ℝ) * (A.card : ℝ) := by
  have hKpos : (0 : ℝ) < K := lt_of_lt_of_le one_pos hK
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  let R₃₂ : Finset F := ((A ×ˢ A ×ˢ A) ×ˢ (A ×ˢ A)).image fun p =>
    (p.1.1 * p.1.2.1 * p.1.2.2) * (p.2.1 * p.2.2)⁻¹
  let W : Finset F := ((C - D) ×ˢ R₃₂).image fun p => p.1 * p.2
  have hW_le : (W.card : ℝ) ≤ C_W * K ^ (42 : ℝ) * (A.card : ℝ) := hW_bound
  let F_z : F → Finset (F × F × F × F) := fun z =>
    (W ×ˢ W ×ˢ W ×ˢ W).filter fun x => x.1 - x.2.1 + x.2.2.1 - x.2.2.2 = z
  have hFz_ge : ∀ z ∈ C' * D' - C' * D',
      ((F_z z).card : ℝ) ≥ c₃ * K ^ (-(3 : ℝ)) * (A.card : ℝ) ^ 3 := by
    intro z hz
    rcases Finset.mem_sub.mp hz with ⟨p₁, hp₁, p₂, hp₂, rfl⟩
    rcases Finset.mem_mul.mp hp₁ with ⟨c, hc, d, hd, rfl⟩
    rcases Finset.mem_mul.mp hp₂ with ⟨c', hc', d', hd', rfl⟩
    have hc'0 : c' ≠ 0 := fun h => h0 (h ▸ hCA (hC'C hc'))
    have hd'0 : d' ≠ 0 := fun h => h0 (h ▸ hDA (hD'D hd'))
    let Sol := ((C ×ˢ D) ×ˢ (C ×ˢ D) ×ˢ (C ×ˢ D)).filter fun t =>
      (t.1.1 * t.1.2 * t.2.2.1 * t.2.2.2) * (t.2.1.1 * t.2.1.2)⁻¹ = c * d
    have hSol_ge : (Sol.card : ℝ) ≥ c₃ * K ^ (-(3 : ℝ)) * (A.card : ℝ) ^ 5 := hrep_mul c hc d hd
    have hfib : Sol.card = ∑ q₂ ∈ C ×ˢ D, (Sol.filter fun t => t.2.1 = q₂).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro t ht
      exact (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2).1
    have hCD_ne : (C ×ˢ D).Nonempty := Finset.Nonempty.product hC_ne hD_ne
    have hCD_le : ((C ×ˢ D).card : ℝ) ≤ (A.card : ℝ) ^ 2 := by
      have hnat : (C ×ˢ D).card ≤ A.card * A.card := by
        rw [Finset.card_product]
        exact Nat.mul_le_mul (Finset.card_le_card hCA) (Finset.card_le_card hDA)
      have hsq : ((A.card * A.card : ℕ) : ℝ) = (A.card : ℝ) ^ 2 := by push_cast; ring
      rw [← hsq]; exact_mod_cast hnat
    have hex_q2 : ∃ q₂ ∈ C ×ˢ D,
        ((Sol.filter fun t => t.2.1 = q₂).card : ℝ) ≥ c₃ * K ^ (-(3 : ℝ)) * (A.card : ℝ) ^ 3 := by
      by_contra hno
      push_neg at hno
      have hlt : (Sol.card : ℝ) < ∑ _ ∈ C ×ˢ D, c₃ * K ^ (-(3 : ℝ)) * (A.card : ℝ) ^ 3 := by
        have hcast : (Sol.card : ℝ) = ∑ q₂ ∈ C ×ˢ D, ((Sol.filter fun t => t.2.1 = q₂).card : ℝ) := by
          exact_mod_cast hfib
        rw [hcast]
        exact Finset.sum_lt_sum_of_nonempty hCD_ne hno
      rw [Finset.sum_const, nsmul_eq_mul] at hlt
      have hle2 : ((C ×ˢ D).card : ℝ) * (c₃ * K ^ (-(3 : ℝ)) * (A.card : ℝ) ^ 3) ≤
          (A.card : ℝ) ^ 2 * (c₃ * K ^ (-(3 : ℝ)) * (A.card : ℝ) ^ 3) := by
        gcongr
      have heq5 : (A.card : ℝ) ^ 2 * (c₃ * K ^ (-(3 : ℝ)) * (A.card : ℝ) ^ 3) =
          c₃ * K ^ (-(3 : ℝ)) * (A.card : ℝ) ^ 5 := by ring
      linarith
    rcases hex_q2 with ⟨q₂, hq₂, hSolq⟩
    have hq2C : q₂.1 ∈ C := (Finset.mem_product.mp hq₂).1
    have hq2D : q₂.2 ∈ D := (Finset.mem_product.mp hq₂).2
    have hq21_0 : q₂.1 ≠ 0 := fun h => h0 (h ▸ hCA hq2C)
    have hq22_0 : q₂.2 ≠ 0 := fun h => h0 (h ▸ hDA hq2D)
    let Sol_q := Sol.filter fun t => t.2.1 = q₂
    let Φ : (F × F) × (F × F) × (F × F) → F × F × F × F := fun t =>
      ((t.1.1 - d') * (t.1.2 * t.2.2.1 * t.2.2.2) * (q₂.1 * q₂.2)⁻¹,
       (c' - t.1.2) * (d' * t.2.2.1 * t.2.2.2) * (q₂.1 * q₂.2)⁻¹,
       (t.2.2.1 - q₂.2) * (d' * c' * t.2.2.2) * (q₂.1 * q₂.2)⁻¹,
       (q₂.1 - t.2.2.2) * (d' * c' * q₂.2) * (q₂.1 * q₂.2)⁻¹)
    have hinjOn : Set.InjOn Φ (Sol_q : Set ((F × F) × (F × F) × (F × F))) := by
      intro t₁ ht₁ t₂ ht₂ heq
      have h1mem := Finset.mem_filter.mp ht₁
      have h2mem := Finset.mem_filter.mp ht₂
      have h1sol := (Finset.mem_filter.mp h1mem.1).1
      have h2sol := (Finset.mem_filter.mp h2mem.1).1
      have hq_eq : t₁.2.1 = t₂.2.1 := h1mem.2.trans h2mem.2.symm
      have h1p := Finset.mem_product.mp h1sol
      have h1p1 := Finset.mem_product.mp h1p.1
      have h1p3 := Finset.mem_product.mp (Finset.mem_product.mp h1p.2).2
      have hd1_0 : t₁.1.2 ≠ 0 := fun h => h0 (h ▸ hDA h1p1.2)
      have hc3_0 : t₁.2.2.1 ≠ 0 := fun h => h0 (h ▸ hCA h1p3.1)
      have hd3_0 : t₁.2.2.2 ≠ 0 := fun h => h0 (h ▸ hDA h1p3.2)
      have h4 : (q₂.1 - t₁.2.2.2) * (d' * c' * q₂.2) * (q₂.1 * q₂.2)⁻¹ =
          (q₂.1 - t₂.2.2.2) * (d' * c' * q₂.2) * (q₂.1 * q₂.2)⁻¹ :=
        congrArg (fun x => x.2.2.2) heq
      have hf4 : (d' * c' * q₂.2) * (q₂.1 * q₂.2)⁻¹ ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hd'0 hc'0) hq22_0) (inv_ne_zero (mul_ne_zero hq21_0 hq22_0))
      have h4' : q₂.1 - t₁.2.2.2 = q₂.1 - t₂.2.2.2 := by
        apply mul_right_cancel₀ hf4
        calc (q₂.1 - t₁.2.2.2) * ((d' * c' * q₂.2) * (q₂.1 * q₂.2)⁻¹)
            = (q₂.1 - t₁.2.2.2) * (d' * c' * q₂.2) * (q₂.1 * q₂.2)⁻¹ := by ring
          _ = (q₂.1 - t₂.2.2.2) * (d' * c' * q₂.2) * (q₂.1 * q₂.2)⁻¹ := h4
          _ = (q₂.1 - t₂.2.2.2) * ((d' * c' * q₂.2) * (q₂.1 * q₂.2)⁻¹) := by ring
      have hd3_eq : t₁.2.2.2 = t₂.2.2.2 := sub_right_inj.mp h4'
      have h3 : (t₁.2.2.1 - q₂.2) * (d' * c' * t₁.2.2.2) * (q₂.1 * q₂.2)⁻¹ =
          (t₂.2.2.1 - q₂.2) * (d' * c' * t₂.2.2.2) * (q₂.1 * q₂.2)⁻¹ :=
        congrArg (fun x => x.2.2.1) heq
      rw [← hd3_eq] at h3
      have hf3 : (d' * c' * t₁.2.2.2) * (q₂.1 * q₂.2)⁻¹ ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hd'0 hc'0) hd3_0) (inv_ne_zero (mul_ne_zero hq21_0 hq22_0))
      have h3' : t₁.2.2.1 - q₂.2 = t₂.2.2.1 - q₂.2 := by
        apply mul_right_cancel₀ hf3
        calc (t₁.2.2.1 - q₂.2) * ((d' * c' * t₁.2.2.2) * (q₂.1 * q₂.2)⁻¹)
            = (t₁.2.2.1 - q₂.2) * (d' * c' * t₁.2.2.2) * (q₂.1 * q₂.2)⁻¹ := by ring
          _ = (t₂.2.2.1 - q₂.2) * (d' * c' * t₁.2.2.2) * (q₂.1 * q₂.2)⁻¹ := h3
          _ = (t₂.2.2.1 - q₂.2) * ((d' * c' * t₁.2.2.2) * (q₂.1 * q₂.2)⁻¹) := by ring
      have hc3_eq : t₁.2.2.1 = t₂.2.2.1 := sub_left_inj.mp h3'
      have h2 : (c' - t₁.1.2) * (d' * t₁.2.2.1 * t₁.2.2.2) * (q₂.1 * q₂.2)⁻¹ =
          (c' - t₂.1.2) * (d' * t₂.2.2.1 * t₂.2.2.2) * (q₂.1 * q₂.2)⁻¹ :=
        congrArg (fun x => x.2.1) heq
      rw [← hd3_eq, ← hc3_eq] at h2
      have hf2 : (d' * t₁.2.2.1 * t₁.2.2.2) * (q₂.1 * q₂.2)⁻¹ ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hd'0 hc3_0) hd3_0) (inv_ne_zero (mul_ne_zero hq21_0 hq22_0))
      have h2' : c' - t₁.1.2 = c' - t₂.1.2 := by
        apply mul_right_cancel₀ hf2
        calc (c' - t₁.1.2) * ((d' * t₁.2.2.1 * t₁.2.2.2) * (q₂.1 * q₂.2)⁻¹)
            = (c' - t₁.1.2) * (d' * t₁.2.2.1 * t₁.2.2.2) * (q₂.1 * q₂.2)⁻¹ := by ring
          _ = (c' - t₂.1.2) * (d' * t₁.2.2.1 * t₁.2.2.2) * (q₂.1 * q₂.2)⁻¹ := h2
          _ = (c' - t₂.1.2) * ((d' * t₁.2.2.1 * t₁.2.2.2) * (q₂.1 * q₂.2)⁻¹) := by ring
      have hd1_eq : t₁.1.2 = t₂.1.2 := sub_right_inj.mp h2'
      have h1 : (t₁.1.1 - d') * (t₁.1.2 * t₁.2.2.1 * t₁.2.2.2) * (q₂.1 * q₂.2)⁻¹ =
          (t₂.1.1 - d') * (t₂.1.2 * t₂.2.2.1 * t₂.2.2.2) * (q₂.1 * q₂.2)⁻¹ :=
        congrArg (fun x => x.1) heq
      rw [← hd1_eq, ← hc3_eq, ← hd3_eq] at h1
      have hf1 : (t₁.1.2 * t₁.2.2.1 * t₁.2.2.2) * (q₂.1 * q₂.2)⁻¹ ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hd1_0 hc3_0) hd3_0) (inv_ne_zero (mul_ne_zero hq21_0 hq22_0))
      have h1' : t₁.1.1 - d' = t₂.1.1 - d' := by
        apply mul_right_cancel₀ hf1
        calc (t₁.1.1 - d') * ((t₁.1.2 * t₁.2.2.1 * t₁.2.2.2) * (q₂.1 * q₂.2)⁻¹)
            = (t₁.1.1 - d') * (t₁.1.2 * t₁.2.2.1 * t₁.2.2.2) * (q₂.1 * q₂.2)⁻¹ := by ring
          _ = (t₂.1.1 - d') * (t₁.1.2 * t₁.2.2.1 * t₁.2.2.2) * (q₂.1 * q₂.2)⁻¹ := h1
          _ = (t₂.1.1 - d') * ((t₁.1.2 * t₁.2.2.1 * t₁.2.2.2) * (q₂.1 * q₂.2)⁻¹) := by ring
      have hc1_eq : t₁.1.1 = t₂.1.1 := sub_left_inj.mp h1'
      exact Prod.ext (Prod.ext hc1_eq hd1_eq) (Prod.ext hq_eq (Prod.ext hc3_eq hd3_eq))
    have hW_mem : ∀ c₁ ∈ C, ∀ d₁ ∈ D, ∀ u₁ ∈ A, ∀ u₂ ∈ A, ∀ u₃ ∈ A, ∀ v₁ ∈ A, ∀ v₂ ∈ A,
        (c₁ - d₁) * (u₁ * u₂ * u₃) * (v₁ * v₂)⁻¹ ∈ W := by
      intro c₁ hc₁ d₁ hd₁ u₁ hu₁ u₂ hu₂ u₃ hu₃ v₁ hv₁ v₂ hv₂
      rw [mul_assoc (c₁ - d₁)]
      refine Finset.mem_image.mpr ⟨(c₁ - d₁, (u₁ * u₂ * u₃) * (v₁ * v₂)⁻¹),
        Finset.mem_product.mpr ⟨Finset.mem_sub.mpr ⟨c₁, hc₁, d₁, hd₁, rfl⟩,
          Finset.mem_image.mpr ⟨((u₁, u₂, u₃), (v₁, v₂)),
            Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hu₁, Finset.mem_product.mpr ⟨hu₂, hu₃⟩⟩,
              Finset.mem_product.mpr ⟨hv₁, hv₂⟩⟩, rfl⟩⟩, rfl⟩
    have himg_sub : Sol_q.image Φ ⊆ F_z (c * d - c' * d') := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
      have htmem := Finset.mem_filter.mp ht
      have htsol := Finset.mem_filter.mp htmem.1
      have htsol_prod := Finset.mem_product.mp htsol.1
      have hp1 := Finset.mem_product.mp htsol_prod.1
      have hp3 := Finset.mem_product.mp (Finset.mem_product.mp htsol_prod.2).2
      have hq2_eq : t.2.1 = q₂ := htmem.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩⟩, ?_⟩
      · exact hW_mem t.1.1 hp1.1 d' (hD'D hd') t.1.2 (hDA hp1.2) t.2.2.1 (hCA hp3.1) t.2.2.2 (hDA hp3.2) q₂.1 (hCA hq2C) q₂.2 (hDA hq2D)
      · exact hW_mem c' (hC'C hc') t.1.2 hp1.2 d' (hDA (hD'D hd')) t.2.2.1 (hCA hp3.1) t.2.2.2 (hDA hp3.2) q₂.1 (hCA hq2C) q₂.2 (hDA hq2D)
      · exact hW_mem t.2.2.1 hp3.1 q₂.2 hq2D d' (hDA (hD'D hd')) c' (hCA (hC'C hc')) t.2.2.2 (hDA hp3.2) q₂.1 (hCA hq2C) q₂.2 (hDA hq2D)
      · exact hW_mem q₂.1 hq2C t.2.2.2 hp3.2 d' (hDA (hD'D hd')) c' (hCA (hC'C hc')) q₂.2 (hDA hq2D) q₂.1 (hCA hq2C) q₂.2 (hDA hq2D)
      · have hcd_eq := htsol.2
        rw [hq2_eq] at hcd_eq
        dsimp only [Φ]
        rw [← hcd_eq]
        field_simp
        ring
    have hcard_le : Sol_q.card ≤ (F_z (c * d - c' * d')).card := by
      rw [← Finset.card_image_of_injOn hinjOn]
      exact Finset.card_le_card himg_sub
    exact hSolq.trans (Nat.cast_le.mpr hcard_le)
  have hdisj : ∀ z₁ ∈ C' * D' - C' * D', ∀ z₂ ∈ C' * D' - C' * D', z₁ ≠ z₂ →
      Disjoint (F_z z₁) (F_z z₂) := by
    intro z₁ _ z₂ _ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
  have hbi_sub : (C' * D' - C' * D').biUnion F_z ⊆ W ×ˢ W ×ˢ W ×ˢ W := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨z, _, hxz⟩
    exact (Finset.mem_filter.mp hxz).1
  have htotal : ((C' * D' - C' * D').card : ℝ) * (c₃ * K ^ (-(3 : ℝ)) * (A.card : ℝ) ^ 3) ≤
      (W.card : ℝ) ^ 4 := by
    have h1 : ((C' * D' - C' * D').card : ℝ) * (c₃ * K ^ (-(3 : ℝ)) * (A.card : ℝ) ^ 3) ≤
        (((C' * D' - C' * D').biUnion F_z).card : ℝ) := by
      rw [Finset.card_biUnion hdisj]
      push_cast
      calc ((C' * D' - C' * D').card : ℝ) * (c₃ * K ^ (-(3 : ℝ)) * (A.card : ℝ) ^ 3)
          = ∑ _ ∈ C' * D' - C' * D', c₃ * K ^ (-(3 : ℝ)) * (A.card : ℝ) ^ 3 := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ z ∈ C' * D' - C' * D', ((F_z z).card : ℝ) := Finset.sum_le_sum hFz_ge
    have h2 : (((C' * D' - C' * D').biUnion F_z).card : ℝ) ≤ (W.card : ℝ) ^ 4 := by
      have hnat : ((C' * D' - C' * D').biUnion F_z).card ≤ W.card ^ 4 := by
        calc ((C' * D' - C' * D').biUnion F_z).card
            ≤ (W ×ˢ W ×ˢ W ×ˢ W).card := Finset.card_le_card hbi_sub
          _ = W.card ^ 4 := by simp only [Finset.card_product]; ring
      exact_mod_cast hnat
    exact h1.trans h2
  have hW4 : (W.card : ℝ) ^ 4 ≤ (C_W * K ^ (42 : ℝ) * (A.card : ℝ)) ^ 4 := by
    gcongr
  have hden_pos : 0 < c₃ * K ^ (-(3 : ℝ)) * (A.card : ℝ) ^ 3 := by positivity
  have hrpow3 : K ^ (-(3 : ℝ)) = (K ^ 3)⁻¹ := by
    rw [Real.rpow_neg hKpos.le]; congr 1; norm_cast
  have hrpow42 : K ^ (42 : ℝ) = K ^ (42 : ℕ) := by norm_cast
  have hrpow171 : K ^ (171 : ℝ) = K ^ (171 : ℕ) := by norm_cast
  calc ((C' * D' - C' * D').card : ℝ)
      ≤ ((C_W * K ^ (42 : ℝ) * (A.card : ℝ)) ^ 4) / (c₃ * K ^ (-(3 : ℝ)) * (A.card : ℝ) ^ 3) :=
          (le_div_iff₀ hden_pos).mpr (htotal.trans hW4)
    _ = (C_W ^ 4 / c₃) * K ^ (171 : ℝ) * (A.card : ℝ) := by
        rw [hrpow3, hrpow42, hrpow171]
        field_simp
        ring

private lemma c_fin_mul_eq (c₂ C₄ : ℝ) (hc₂ : c₂ ≠ 0) :
    C₄ * (c₂ ^ 12 / C₄ ^ 3)⁻¹ = C₄ ^ 4 / c₂ ^ 12 := by
  field_simp [hc₂]
  ring

private lemma c_fin_prod_eq (c₂ C₄ : ℝ) (hc₂ : c₂ ≠ 0) (hC₄ : C₄ ≠ 0) :
    (C₄ ^ 3 / c₂ ^ 8) * (c₂ ^ 12 / C₄ ^ 3) = c₂ ^ 4 := by
  field_simp [hc₂, hC₄]
  ring

private lemma katz_tao_lemma_2_4_nonzero :
    ∃ (c C C' : ℝ), 0 < c ∧ 0 < C ∧ 0 < C' ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (A : Finset F) (K : ℝ),
        A.Nonempty → (0 : F) ∉ A → 1 ≤ K →
        ((Specs.MainStatement.sumset A A).card : ℝ) ≤ K * (A.card : ℝ) →
        ((Specs.MainStatement.prodset A A).card : ℝ) ≤ K * (A.card : ℝ) →
        ∃ A' ⊆ A, A'.Nonempty ∧
          (A'.card : ℝ) ≥ c * K ^ (-C) * (A.card : ℝ) ∧
          ((Specs.MainStatement.sumset
            (Specs.MainStatement.prodset A' A')
            ((Specs.MainStatement.prodset A' A').image (-·))).card : ℝ) ≤
            C' * K ^ C * (A'.card : ℝ) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hbsg⟩ := Impl.Combinatorics.BalogSzemerediGowers.bipartite_path3_lemma
  let c₂ : ℝ := c₀ * (2 : ℝ) ^ (-C₀)
  let c₁ : ℝ := c₀ * (2 : ℝ) ^ (-C₀ - 3)
  let C_W : ℝ := c₁⁻¹
  let c₃ : ℝ := c₂ ^ 9 / 8
  let C₄ : ℝ := C_W ^ 4 / c₃
  let c_fin : ℝ := c₂ ^ 12 / C₄ ^ 3
  let C'_fin : ℝ := C₄ ^ 4 / c₂ ^ 12
  have hc₂ : 0 < c₂ := by dsimp [c₂]; positivity
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hCW : 0 < C_W := by dsimp [C_W]; positivity
  have hc₃ : 0 < c₃ := by dsimp [c₃]; positivity
  have hC₄ : 0 < C₄ := by dsimp [C₄]; positivity
  have hc_fin : 0 < c_fin := by dsimp [c_fin]; positivity
  have hC'_fin : 0 < C'_fin := by dsimp [C'_fin]; positivity
  refine ⟨c_fin, (684 : ℝ), C'_fin, hc_fin, by norm_num, hC'_fin, ?_⟩
  intro F _ _ _ A K hA h0 hK hsum hprod
  have hKpos : (0 : ℝ) < K := lt_of_lt_of_le one_pos hK
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  obtain ⟨C, hCA, D, hDA, hC_ne, hD_ne, hC_card, hD_card, hrep_add⟩ :=
    exists_CD_add6 A K c₀ C₀ hbsg hA hK hsum
  have hW := exists_W_mul_bound A C D K c₁ hA h0 hK hc₁ hprod hrep_add
  obtain ⟨C', hC'C, D', hD'D, hC'_ne, hD'_ne, hC'_card, hD'_card, hrep_mul⟩ :=
    exists_CD'_mul6 A C D K c₂ c₀ C₀ hc₂ hbsg rfl hA h0 hK hCA hDA hC_ne hD_ne hC_card hD_card hprod
  have hCD'_sub : ((C' * D' - C' * D').card : ℝ) ≤ C₄ * K ^ (171 : ℝ) * (A.card : ℝ) :=
    prod_sub_prod_bound A C D C' D' K C_W c₃ hA h0 hK hc₃ hCA hDA hC_ne hD_ne hC'C hD'D hW hrep_mul
  have hCD'_le_sub : (C' * D').card ≤ (C' * D' - C' * D').card := by
    rcases hC'_ne with ⟨c₀', hc₀'⟩
    rcases hD'_ne with ⟨d₀', hd₀'⟩
    let x₀ := c₀' * d₀'
    have hx₀ : x₀ ∈ C' * D' := Finset.mem_mul.mpr ⟨c₀', hc₀', d₀', hd₀', rfl⟩
    have hinj : Function.Injective (fun x : F => x - x₀) := fun a b h => sub_left_inj.mp h
    rw [← Finset.card_image_of_injective (C' * D') hinj]
    refine Finset.card_le_card fun y hy => ?_
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact Finset.mem_sub.mpr ⟨x, hx, x₀, hx₀, rfl⟩
  have hCD'_le_C' : ((C' * D').card : ℝ) ≤ (C₄ / c₂ ^ 2) * K ^ (171 : ℝ) * (C'.card : ℝ) := by
    have h1 : ((C' * D').card : ℝ) ≤ C₄ * K ^ (171 : ℝ) * (A.card : ℝ) :=
      (Nat.cast_le.mpr hCD'_le_sub).trans hCD'_sub
    have h2 : C₄ * K ^ (171 : ℝ) * (A.card : ℝ) ≤
        (C₄ / c₂ ^ 2) * K ^ (171 : ℝ) * (C'.card : ℝ) := by
      have heq : (C₄ / c₂ ^ 2) * K ^ (171 : ℝ) * (C'.card : ℝ) =
          C₄ * K ^ (171 : ℝ) * ((C'.card : ℝ) / c₂ ^ 2) := by ring
      rw [heq]
      gcongr
      exact (le_div_iff₀ (by positivity)).mpr (by linarith [hC'_card])
    exact h1.trans h2
  have hC'0 : (0 : F) ∉ C' := fun h => h0 (hCA (hC'C h))
  have hD'0 : (0 : F) ∉ D' := fun h => h0 (hDA (hD'D h))
  let C'u := toUnits C' hC'0
  let D'u := toUnits D' hD'0
  have hC'u_ne : C'u.Nonempty := by
    rcases hC'_ne with ⟨c, hc⟩
    exact ⟨Units.mk0 c (fun h => hC'0 (h ▸ hc)), (mem_toUnits hC'0).mpr hc⟩
  have hD'u_ne : D'u.Nonempty := by
    rcases hD'_ne with ⟨d, hd⟩
    exact ⟨Units.mk0 d (fun h => hD'0 (h ▸ hd)), (mem_toUnits hD'0).mpr hd⟩
  have hC'u_card : C'u.card = C'.card := card_toUnits C' hC'0
  have hD'u_card : D'u.card = D'.card := card_toUnits D' hD'0
  let K' : ℝ := (C₄ / c₂ ^ 2) * K ^ (171 : ℝ)
  have hmul_u : ((Specs.MainStatement.prodset C'u D'u).card : ℝ) ≤ K' * (C'u.card : ℝ) := by
    rw [card_prodset_toUnits C' D' hC'0 hD'0, hC'u_card]
    simpa [prodset_eq_mul, K'] using hCD'_le_C'
  have hPR_u :=
    Impl.Combinatorics.SumsetFoundations.plunnecke_ruzsa_mul C'u D'u K' hC'u_ne hD'u_ne hmul_u 2 0
  have hD'D'_card : ((Specs.MainStatement.prodset D'u D'u).card : ℝ) ≤ K' ^ 2 * (C'u.card : ℝ) := by
    have heq1 : Specs.MainStatement.prodset
        (Specs.CombinatoricsHelpers.iterProd D'u 2)
        ((Specs.CombinatoricsHelpers.iterProd D'u 0).image (·⁻¹)) =
        Specs.MainStatement.prodset D'u D'u := by
      simp only [Specs.CombinatoricsHelpers.iterProd, prodset_eq_mul]
      ext x
      simp [Finset.mem_mul]
    rw [← heq1]
    simpa [show (2 + 0 : ℕ) = 2 by rfl] using hPR_u
  letI : DecidableEq (Additive Fˣ) := inferInstance
  have hofMul_inj : Function.Injective (Additive.ofMul : Fˣ → Additive Fˣ) :=
    fun _ _ h => h
  let C'a : Finset (Additive Fˣ) := C'u.image Additive.ofMul
  let D'a : Finset (Additive Fˣ) := D'u.image Additive.ofMul
  let D'na : Finset (Additive Fˣ) := D'a.image (-·)
  have hD'na_ne : D'na.Nonempty := hD'u_ne.image _ |>.image _
  have hD'na_card : D'na.card = D'.card := by
    rw [Finset.card_image_of_injective _ neg_injective,
        Finset.card_image_of_injective _ hofMul_inj, hD'u_card]
  have htri := Impl.Combinatorics.SumsetFoundations.ruzsa_triangle_ineq C'a D'na D'a hD'na_ne
  have htri_div : (Specs.MainStatement.sumset C'a (D'a.image (-·))).card =
      (Specs.MainStatement.prodset C'u (D'u.image (·⁻¹))).card := by
    have heq : Specs.MainStatement.sumset C'a (D'a.image (-·)) =
        (Specs.MainStatement.prodset C'u (D'u.image (·⁻¹))).image Additive.ofMul := by
      ext z
      simp only [Specs.MainStatement.sumset, Specs.MainStatement.prodset, Finset.mem_image,
        Finset.mem_product, C'a, D'a]
      constructor
      · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy⟩
        rcases hx with ⟨c, hc, hxc⟩
        rcases hy with ⟨u, hu, huy⟩
        rcases hu with ⟨d, hd, hud⟩
        refine ⟨c * d⁻¹, ⟨(c, d⁻¹), ⟨hc, ⟨d, hd, rfl⟩⟩, rfl⟩, ?_⟩
        rw [← hxy, ← hxc, ← huy, ← hud]
        simp [ofMul_mul, ofMul_inv]
      · rintro ⟨w, ⟨⟨c, d'⟩, ⟨hc, ⟨d, hd, hdd'⟩⟩, hcd⟩, hw⟩
        refine ⟨(Additive.ofMul c, -Additive.ofMul d),
          ⟨⟨c, hc, rfl⟩, ⟨Additive.ofMul d, ⟨d, hd, rfl⟩, rfl⟩⟩, ?_⟩
        rw [← hw, ← hcd, ← hdd']
        simp [ofMul_mul, ofMul_inv]
    rw [heq, Finset.card_image_of_injective _ hofMul_inj]
  have htri_mul : (Specs.MainStatement.sumset C'a (D'na.image (-·))).card =
      (Specs.MainStatement.prodset C'u D'u).card := by
    have heq : Specs.MainStatement.sumset C'a (D'na.image (-·)) =
        (Specs.MainStatement.prodset C'u D'u).image Additive.ofMul := by
      ext z
      simp only [Specs.MainStatement.sumset, Specs.MainStatement.prodset, Finset.mem_image,
        Finset.mem_product, C'a, D'na, D'a]
      constructor
      · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy⟩
        rcases hx with ⟨c, hc, hxc⟩
        rcases hy with ⟨v, hv, hvy⟩
        rcases hv with ⟨u, hu, huv⟩
        rcases hu with ⟨d, hd, hud⟩
        refine ⟨c * d, ⟨(c, d), ⟨hc, hd⟩, rfl⟩, ?_⟩
        rw [← hxy, ← hxc, ← hvy, ← huv, ← hud]
        simp [ofMul_mul]
      · rintro ⟨w, ⟨⟨c, d⟩, ⟨hc, hd⟩, hcd⟩, hw⟩
        refine ⟨(Additive.ofMul c, -(-Additive.ofMul d)),
          ⟨⟨c, hc, rfl⟩, ⟨-Additive.ofMul d, ⟨Additive.ofMul d, ⟨d, hd, rfl⟩, rfl⟩, rfl⟩⟩, ?_⟩
        rw [← hw, ← hcd]
        simp [ofMul_mul]
    rw [heq, Finset.card_image_of_injective _ hofMul_inj]
  have htri_DD : (Specs.MainStatement.sumset D'na (D'a.image (-·))).card =
      (Specs.MainStatement.prodset D'u D'u).card := by
    have heq : Specs.MainStatement.sumset D'na (D'a.image (-·)) =
        ((Specs.MainStatement.prodset D'u D'u).image (·⁻¹)).image Additive.ofMul := by
      ext z
      simp only [Specs.MainStatement.sumset, Specs.MainStatement.prodset, Finset.mem_image,
        Finset.mem_product, D'na, D'a]
      constructor
      · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy⟩
        rcases hx with ⟨v₁, hv₁, hxv₁⟩
        rcases hv₁ with ⟨d₁, hd₁, hd₁v₁⟩
        rcases hy with ⟨v₂, hv₂, hyv₂⟩
        rcases hv₂ with ⟨d₂, hd₂, hd₂v₂⟩
        refine ⟨(d₁ * d₂)⁻¹, ⟨d₁ * d₂, ⟨(d₁, d₂), ⟨hd₁, hd₂⟩, rfl⟩, rfl⟩, ?_⟩
        rw [← hxy, ← hxv₁, ← hd₁v₁, ← hyv₂, ← hd₂v₂]
        simp [ofMul_inv, ofMul_mul, add_comm]
      · rintro ⟨w, ⟨w', ⟨⟨d₁, d₂⟩, ⟨hd₁, hd₂⟩, hdd⟩, hww'⟩, hw⟩
        refine ⟨(-Additive.ofMul d₁, -Additive.ofMul d₂),
          ⟨⟨Additive.ofMul d₁, ⟨d₁, hd₁, rfl⟩, rfl⟩, ⟨Additive.ofMul d₂, ⟨d₂, hd₂, rfl⟩, rfl⟩⟩, ?_⟩
        rw [← hw, ← hww', ← hdd]
        simp [ofMul_inv, ofMul_mul, add_comm]
    rw [heq, Finset.card_image_of_injective _ hofMul_inj, Finset.card_image_of_injective _ inv_injective]
  rw [hD'na_card, htri_div, htri_mul, htri_DD] at htri
  let Qu := Specs.MainStatement.prodset C'u (D'u.image (·⁻¹))
  let Q : Finset F := Qu.image (Units.val : Fˣ → F)
  have hD'_pos : (0 : ℝ) < (D'.card : ℝ) := Nat.cast_pos.mpr hD'_ne.card_pos
  have hQ_card : (Q.card : ℝ) ≤ (C₄ ^ 3 / c₂ ^ 8) * K ^ (513 : ℝ) * (A.card : ℝ) := by
    have h1 : (Q.card : ℝ) ≤ (Qu.card : ℝ) := Nat.cast_le.mpr Finset.card_image_le
    have hK'nn : 0 ≤ K' := by dsimp [K']; positivity
    have h2 : (D'.card : ℝ) * (Qu.card : ℝ) ≤
        (K' * (C'u.card : ℝ)) * (K' ^ 2 * (C'u.card : ℝ)) :=
      htri.trans (mul_le_mul hmul_u hD'D'_card (Nat.cast_nonneg (α := ℝ) _)
        (mul_nonneg hK'nn (Nat.cast_nonneg (α := ℝ) _)))
    have h3 : (K' * (C'u.card : ℝ)) * (K' ^ 2 * (C'u.card : ℝ)) ≤
        (K' ^ 3 * (A.card : ℝ) ^ 2) := by
      rw [hC'u_card]
      have hK' : 0 ≤ K' := by dsimp [K']; positivity
      calc (K' * (C'.card : ℝ)) * (K' ^ 2 * (C'.card : ℝ))
          = K' ^ 3 * (C'.card : ℝ) ^ 2 := by ring
        _ ≤ K' ^ 3 * (A.card : ℝ) ^ 2 := by gcongr; exact hC'C.trans hCA
    have h4 : (Qu.card : ℝ) ≤ (K' ^ 3 * (A.card : ℝ) ^ 2) / (D'.card : ℝ) :=
      (le_div_iff₀' hD'_pos).mpr (h2.trans h3)
    have h5 : (K' ^ 3 * (A.card : ℝ) ^ 2) / (D'.card : ℝ) ≤
        (K' ^ 3 * (A.card : ℝ) ^ 2) / (c₂ ^ 2 * (A.card : ℝ)) := by
      gcongr
    have hrpow171 : (K ^ (171 : ℝ)) ^ 3 = K ^ (513 : ℝ) := by
      rw [← Real.rpow_natCast (K ^ (171 : ℝ)) 3, ← Real.rpow_mul hKpos.le]
      norm_num
    have h6 : (K' ^ 3 * (A.card : ℝ) ^ 2) / (c₂ ^ 2 * (A.card : ℝ)) =
        (C₄ ^ 3 / c₂ ^ 8) * K ^ (513 : ℝ) * (A.card : ℝ) := by
      dsimp [K']
      have hpow : ((C₄ / c₂ ^ 2) * K ^ (171 : ℝ)) ^ 3 = (C₄ ^ 3 / c₂ ^ 6) * (K ^ (171 : ℝ)) ^ 3 := by ring
      rw [hpow, hrpow171]
      field_simp
      ring
    exact h1.trans (h4.trans (h5.trans h6.le))
  have hQ_ne : Q.Nonempty := by
    rcases hC'u_ne with ⟨cu, hcu⟩
    rcases hD'u_ne with ⟨du, hdu⟩
    refine ⟨(cu * du⁻¹ : Fˣ), Finset.mem_image.mpr ⟨cu * du⁻¹, ?_, rfl⟩⟩
    dsimp only [Qu]
    rw [prodset_inv_eq_div]
    exact Finset.mem_div.mpr ⟨cu, hcu, du, hdu, div_eq_mul_inv _ _⟩
  have hQ_zero : (0 : F) ∉ Q := by
    intro h
    rcases Finset.mem_image.mp h with ⟨u, _, hu⟩
    exact Units.ne_zero u hu
  have hfib_Q : ∀ p ∈ C' ×ˢ D', p.1 * p.2⁻¹ ∈ Q := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have hp10 : p.1 ≠ 0 := fun h => hC'0 (h ▸ hp1)
    have hp20 : p.2 ≠ 0 := fun h => hD'0 (h ▸ hp2)
    let u₁ := Units.mk0 p.1 hp10
    let u₂ := Units.mk0 p.2 hp20
    refine Finset.mem_image.mpr ⟨u₁ * u₂⁻¹, ?_, ?_⟩
    · dsimp only [Qu]
      rw [prodset_inv_eq_div]
      exact Finset.mem_div.mpr ⟨u₁, (mem_toUnits hC'0).mpr hp1, u₂, (mem_toUnits hD'0).mpr hp2,
        div_eq_mul_inv _ _⟩
    · simp [u₁, u₂]
  have hCD'_prod : ((C' ×ˢ D').card : ℝ) ≥ c₂ ^ 4 * (A.card : ℝ) ^ 2 := by
    rw [Finset.card_product]; push_cast
    calc c₂ ^ 4 * (A.card : ℝ) ^ 2 = (c₂ ^ 2 * (A.card : ℝ)) * (c₂ ^ 2 * (A.card : ℝ)) := by ring
      _ ≤ (C'.card : ℝ) * (D'.card : ℝ) := by gcongr
  have hex_z0 : ∃ z₀ ∈ Q,
      (((C' ×ˢ D').filter fun p => p.1 * p.2⁻¹ = z₀).card : ℝ) ≥
        c_fin * K ^ (-(513 : ℝ)) * (A.card : ℝ) := by
    by_contra hno
    push_neg at hno
    have hfib_eq : (C' ×ˢ D').card = ∑ z ∈ Q, ((C' ×ˢ D').filter fun p => p.1 * p.2⁻¹ = z).card :=
      Finset.card_eq_sum_card_fiberwise hfib_Q
    have hlt : ((C' ×ˢ D').card : ℝ) < ∑ _ ∈ Q, c_fin * K ^ (-(513 : ℝ)) * (A.card : ℝ) := by
      have hcast : ((C' ×ˢ D').card : ℝ) =
          ∑ z ∈ Q, (((C' ×ˢ D').filter fun p => p.1 * p.2⁻¹ = z).card : ℝ) := by
        exact_mod_cast hfib_eq
      rw [hcast]
      exact Finset.sum_lt_sum_of_nonempty hQ_ne hno
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have hrpow513 : K ^ (-(513 : ℝ)) = (K ^ (513 : ℝ))⁻¹ := Real.rpow_neg hKpos.le (513 : ℝ)
    have hprod_le : (Q.card : ℝ) * (c_fin * K ^ (-(513 : ℝ)) * (A.card : ℝ)) ≤
        c₂ ^ 4 * (A.card : ℝ) ^ 2 := by
      have hK513 : K ^ (513 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hKpos _)
      have hcp : (C₄ ^ 3 / c₂ ^ 8) * c_fin = c₂ ^ 4 := c_fin_prod_eq c₂ C₄ hc₂.ne' hC₄.ne'
      calc (Q.card : ℝ) * (c_fin * K ^ (-(513 : ℝ)) * (A.card : ℝ))
          ≤ ((C₄ ^ 3 / c₂ ^ 8) * K ^ (513 : ℝ) * (A.card : ℝ)) *
              (c_fin * K ^ (-(513 : ℝ)) * (A.card : ℝ)) := by gcongr
        _ = ((C₄ ^ 3 / c₂ ^ 8) * c_fin) * (K ^ (513 : ℝ) * (K ^ (513 : ℝ))⁻¹) * (A.card : ℝ) ^ 2 := by
            rw [hrpow513]; ring
        _ = c₂ ^ 4 * (A.card : ℝ) ^ 2 := by
            rw [hcp, mul_inv_cancel₀ hK513, mul_one]
    linarith
  rcases hex_z0 with ⟨z₀, hz₀, hfib_z₀⟩
  have hz₀_ne : z₀ ≠ 0 := fun h => hQ_zero (h ▸ hz₀)
  let A' : Finset F := C'.filter fun x => ∃ y ∈ D', x = y * z₀
  have hA'_sub : A' ⊆ A := (Finset.filter_subset _ _).trans (hC'C.trans hCA)
  have hA'_card_eq : A'.card = ((C' ×ˢ D').filter fun p => p.1 * p.2⁻¹ = z₀).card := by
    have hinj : Set.InjOn (fun p : F × F => p.1)
        (((C' ×ˢ D').filter fun p => p.1 * p.2⁻¹ = z₀) : Set (F × F)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hp1m := Finset.mem_filter.mp hp₁
      have hp2m := Finset.mem_filter.mp hp₂
      have hp1D := (Finset.mem_product.mp hp1m.1).2
      have hp2D := (Finset.mem_product.mp hp2m.1).2
      have hp10 : p₁.2 ≠ 0 := fun h => hD'0 (h ▸ hp1D)
      have hp20 : p₂.2 ≠ 0 := fun h => hD'0 (h ▸ hp2D)
      have h1' : p₁.1 = z₀ * p₁.2 := by
        calc p₁.1 = (p₁.1 * p₁.2⁻¹) * p₁.2 := by field_simp [hp10]
          _ = z₀ * p₁.2 := by rw [hp1m.2]
      have h2' : p₂.1 = z₀ * p₂.2 := by
        calc p₂.1 = (p₂.1 * p₂.2⁻¹) * p₂.2 := by field_simp [hp20]
          _ = z₀ * p₂.2 := by rw [hp2m.2]
      have h2eq : p₁.2 = p₂.2 := mul_left_cancel₀ hz₀_ne (h1'.symm.trans (heq.trans h2'))
      exact Prod.ext heq h2eq
    have himg : ((C' ×ˢ D').filter fun p => p.1 * p.2⁻¹ = z₀).image (fun p : F × F => p.1) = A' := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, A']
      constructor
      · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hab⟩, rfl⟩
        refine ⟨ha, b, hb, ?_⟩
        calc a = (a * b⁻¹) * b := (inv_mul_cancel_right₀ (fun h => hD'0 (h ▸ hb)) a).symm
          _ = b * z₀ := by rw [hab]; ring
      · rintro ⟨hx, y, hy, rfl⟩
        refine ⟨(y * z₀, y), ⟨⟨hx, hy⟩, ?_⟩, rfl⟩
        rw [mul_comm y z₀, mul_assoc, mul_inv_cancel₀ (fun h => hD'0 (h ▸ hy)), mul_one]
    rw [← himg, Finset.card_image_of_injOn hinj]
  have hA'_ge_513 : (A'.card : ℝ) ≥ c_fin * K ^ (-(513 : ℝ)) * (A.card : ℝ) := by
    rw [hA'_card_eq]
    exact hfib_z₀
  have hA'_ne : A'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h_empty
    have h0' : (A'.card : ℝ) = 0 := by simp [h_empty]
    have hpos' : 0 < c_fin * K ^ (-(513 : ℝ)) * (A.card : ℝ) := by positivity
    linarith
  have hA'_ge_684 : (A'.card : ℝ) ≥ c_fin * K ^ (-(684 : ℝ)) * (A.card : ℝ) := by
    have hK_pow : K ^ (-(684 : ℝ)) ≤ K ^ (-(513 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hK (by norm_num)
    calc c_fin * K ^ (-(684 : ℝ)) * (A.card : ℝ)
        ≤ c_fin * K ^ (-(513 : ℝ)) * (A.card : ℝ) := by gcongr
      _ ≤ (A'.card : ℝ) := hA'_ge_513
  have hprod_sub_sub : Specs.MainStatement.sumset
      (Specs.MainStatement.prodset A' A')
      ((Specs.MainStatement.prodset A' A').image (-·)) ⊆
      (C' * D' - C' * D').image (· * z₀) := by
    rw [sumset_neg_eq_sub, prodset_eq_mul]
    intro w hw
    rcases Finset.mem_sub.mp hw with ⟨p₁, hp₁, p₂, hp₂, rfl⟩
    rcases Finset.mem_mul.mp hp₁ with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
    rcases Finset.mem_mul.mp hp₂ with ⟨b₁, hb₁, b₂, hb₂, rfl⟩
    have ha₁C : a₁ ∈ C' := (Finset.mem_filter.mp ha₁).1
    have hb₁C : b₁ ∈ C' := (Finset.mem_filter.mp hb₁).1
    rcases (Finset.mem_filter.mp ha₂).2 with ⟨d₂, hd₂, rfl⟩
    rcases (Finset.mem_filter.mp hb₂).2 with ⟨d₄, hd₄, rfl⟩
    refine Finset.mem_image.mpr ⟨a₁ * d₂ - b₁ * d₄,
      Finset.mem_sub.mpr ⟨a₁ * d₂, Finset.mem_mul.mpr ⟨a₁, ha₁C, d₂, hd₂, rfl⟩,
        b₁ * d₄, Finset.mem_mul.mpr ⟨b₁, hb₁C, d₄, hd₄, rfl⟩, rfl⟩, by ring⟩
  have hinj_z₀ : Function.Injective (fun x : F => x * z₀) := fun a b h => mul_right_cancel₀ hz₀_ne h
  have hfinal_bound : ((Specs.MainStatement.sumset
      (Specs.MainStatement.prodset A' A')
      ((Specs.MainStatement.prodset A' A').image (-·))).card : ℝ) ≤
      C'_fin * K ^ (684 : ℝ) * (A'.card : ℝ) := by
    have h1 : ((Specs.MainStatement.sumset
        (Specs.MainStatement.prodset A' A')
        ((Specs.MainStatement.prodset A' A').image (-·))).card : ℝ) ≤
        ((C' * D' - C' * D').card : ℝ) := by
      have hn := Finset.card_le_card hprod_sub_sub
      rw [Finset.card_image_of_injective _ hinj_z₀] at hn
      exact_mod_cast hn
    have hrpow_add : K ^ (171 : ℝ) * K ^ (513 : ℝ) = K ^ (684 : ℝ) := by
      rw [← Real.rpow_add hKpos]
      norm_num
    have hA_le : (A.card : ℝ) ≤ c_fin⁻¹ * K ^ (513 : ℝ) * (A'.card : ℝ) := by
      have hK513 : K ^ (513 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hKpos _)
      have hc_ne : c_fin ≠ 0 := ne_of_gt hc_fin
      have hnn : 0 ≤ c_fin⁻¹ * K ^ (513 : ℝ) :=
        mul_nonneg (inv_nonneg.mpr hc_fin.le) (Real.rpow_nonneg hKpos.le _)
      have hmul := mul_le_mul_of_nonneg_left hA'_ge_513 hnn
      calc (A.card : ℝ)
          = (c_fin⁻¹ * c_fin) * (K ^ (513 : ℝ) * (K ^ (513 : ℝ))⁻¹) * (A.card : ℝ) := by
              rw [inv_mul_cancel₀ hc_ne, mul_inv_cancel₀ hK513, one_mul, one_mul]
        _ = (c_fin⁻¹ * K ^ (513 : ℝ)) * (c_fin * K ^ (-(513 : ℝ)) * (A.card : ℝ)) := by
              rw [Real.rpow_neg hKpos.le]; ring
        _ ≤ (c_fin⁻¹ * K ^ (513 : ℝ)) * (A'.card : ℝ) := hmul
        _ = c_fin⁻¹ * K ^ (513 : ℝ) * (A'.card : ℝ) := by ring
    have hc_eq : C₄ * c_fin⁻¹ = C'_fin :=
      c_fin_mul_eq c₂ C₄ hc₂.ne'
    calc ((Specs.MainStatement.sumset
          (Specs.MainStatement.prodset A' A')
          ((Specs.MainStatement.prodset A' A').image (-·))).card : ℝ)
        ≤ ((C' * D' - C' * D').card : ℝ) := h1
      _ ≤ C₄ * K ^ (171 : ℝ) * (A.card : ℝ) := hCD'_sub
      _ ≤ C₄ * K ^ (171 : ℝ) * (c_fin⁻¹ * K ^ (513 : ℝ) * (A'.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hA_le (mul_nonneg hC₄.le (Real.rpow_nonneg hKpos.le _))
      _ = (C₄ * c_fin⁻¹) * (K ^ (171 : ℝ) * K ^ (513 : ℝ)) * (A'.card : ℝ) := by ring
      _ = C'_fin * K ^ (684 : ℝ) * (A'.card : ℝ) := by
          rw [hrpow_add, hc_eq]
  exact ⟨A', hA'_sub, hA'_ne, hA'_ge_684, hfinal_bound⟩

/-- Katz-Tao lemma (Lemma 2.4): small `A + A` and `A · A` yields a large refinement `A'`
with small `A' · A' - A' · A'`. -/
theorem katz_tao_lemma_2_4 :
    ∃ (c C C' : ℝ), 0 < c ∧ 0 < C ∧ 0 < C' ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (A : Finset F) (K : ℝ),
        A.Nonempty → 1 ≤ K →
        ((Specs.MainStatement.sumset A A).card : ℝ) ≤ K * (A.card : ℝ) →
        ((Specs.MainStatement.prodset A A).card : ℝ) ≤ K * (A.card : ℝ) →
        ∃ A' ⊆ A, A'.Nonempty ∧
          (A'.card : ℝ) ≥ c * K ^ (-C) * (A.card : ℝ) ∧
          ((Specs.MainStatement.sumset
            (Specs.MainStatement.prodset A' A')
            ((Specs.MainStatement.prodset A' A').image (-·))).card : ℝ) ≤
            C' * K ^ C * (A'.card : ℝ) := by
  obtain ⟨c₀, C₀, C'₀, hc₀, hC₀, hC'₀, hnz⟩ := katz_tao_lemma_2_4_nonzero
  let c : ℝ := min 1 (c₀ * (2 : ℝ) ^ (-C₀ - 1))
  let C' : ℝ := max 1 (C'₀ * (2 : ℝ) ^ C₀)
  have hc : 0 < c := lt_min one_pos (by positivity)
  have hC' : 0 < C' := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨c, C₀, C', hc, hC₀, hC', ?_⟩
  intro F _ _ _ A K hA hK hsum hprod
  have hKpos : (0 : ℝ) < K := lt_of_lt_of_le one_pos hK
  by_cases hA1 : A.card ≤ 1
  · have hA_eq1 : A.card = 1 := le_antisymm hA1 hA.card_pos
    refine ⟨A, Finset.Subset.rfl, hA, ?_, ?_⟩
    · have hc_le1 : c ≤ 1 := min_le_left _ _
      have hKc : K ^ (-C₀) ≤ 1 := by
        rw [Real.rpow_neg hKpos.le]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hK hC₀.le)
      calc c * K ^ (-C₀) * (A.card : ℝ)
          ≤ 1 * 1 * (A.card : ℝ) := by gcongr
        _ = (A.card : ℝ) := by ring
    · have hprod_le1 : (Specs.MainStatement.prodset A A).card ≤ 1 := by
        rw [prodset_eq_mul]
        calc (A * A).card ≤ A.card * A.card := card_mul_le_mul A A
          _ = 1 := by rw [hA_eq1]
      have hsub_le1 : ((Specs.MainStatement.sumset
          (Specs.MainStatement.prodset A A)
          ((Specs.MainStatement.prodset A A).image (-·))).card : ℝ) ≤ 1 := by
        have hn : (Specs.MainStatement.sumset
            (Specs.MainStatement.prodset A A)
            ((Specs.MainStatement.prodset A A).image (-·))).card ≤ 1 := by
          rw [sumset_neg_eq_sub, ← sumset_neg_eq_sub]
          have h1 : (Specs.MainStatement.sumset (Specs.MainStatement.prodset A A)
              ((Specs.MainStatement.prodset A A).image (-·))).card ≤
              (Specs.MainStatement.prodset A A).card *
                ((Specs.MainStatement.prodset A A).image (-·)).card := by
            rw [sumset_eq_add]
            exact card_add_le_mul _ _
          calc _ ≤ _ := h1
            _ ≤ 1 * 1 := Nat.mul_le_mul hprod_le1 (Finset.card_image_le.trans hprod_le1)
            _ = 1 := rfl
        exact_mod_cast hn
      have h1_le_C' : 1 ≤ C' := le_max_left _ _
      have h1_le_KC : 1 ≤ K ^ C₀ := Real.one_le_rpow hK hC₀.le
      calc ((Specs.MainStatement.sumset
            (Specs.MainStatement.prodset A A)
            ((Specs.MainStatement.prodset A A).image (-·))).card : ℝ)
          ≤ 1 := hsub_le1
        _ = 1 * 1 * 1 := by ring
        _ ≤ C' * K ^ C₀ * (A.card : ℝ) := by
            rw [hA_eq1]; push_cast
            gcongr
  · push_neg at hA1
    let A₀ : Finset F := A.erase 0
    have hA₀_sub : A₀ ⊆ A := Finset.erase_subset _ _
    have h0_not : (0 : F) ∉ A₀ := Finset.not_mem_erase 0 A
    have hA₀_card_ge : A.card - 1 ≤ A₀.card := Finset.pred_card_le_card_erase
    have hA₀_ne : A₀.Nonempty := Finset.card_pos.mp (by omega)
    have hA_le_2A₀ : (A.card : ℝ) ≤ 2 * (A₀.card : ℝ) := by
      have hnat : A.card ≤ 2 * A₀.card := by omega
      exact_mod_cast hnat
    have h2K : 1 ≤ 2 * K := by linarith
    have hsum₀ : ((Specs.MainStatement.sumset A₀ A₀).card : ℝ) ≤ (2 * K) * (A₀.card : ℝ) := by
      have hsub : Specs.MainStatement.sumset A₀ A₀ ⊆ Specs.MainStatement.sumset A A := by
        rw [sumset_eq_add, sumset_eq_add]
        exact Finset.add_subset_add hA₀_sub hA₀_sub
      calc ((Specs.MainStatement.sumset A₀ A₀).card : ℝ)
          ≤ ((Specs.MainStatement.sumset A A).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
        _ ≤ K * (A.card : ℝ) := hsum
        _ ≤ K * (2 * (A₀.card : ℝ)) := by gcongr
        _ = (2 * K) * (A₀.card : ℝ) := by ring
    have hprod₀ : ((Specs.MainStatement.prodset A₀ A₀).card : ℝ) ≤ (2 * K) * (A₀.card : ℝ) := by
      have hsub : Specs.MainStatement.prodset A₀ A₀ ⊆ Specs.MainStatement.prodset A A := by
        rw [prodset_eq_mul, prodset_eq_mul]
        exact Finset.mul_subset_mul hA₀_sub hA₀_sub
      calc ((Specs.MainStatement.prodset A₀ A₀).card : ℝ)
          ≤ ((Specs.MainStatement.prodset A A).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
        _ ≤ K * (A.card : ℝ) := hprod
        _ ≤ K * (2 * (A₀.card : ℝ)) := by gcongr
        _ = (2 * K) * (A₀.card : ℝ) := by ring
    obtain ⟨A', hA'A₀, hA'_ne, hA'_size, hA'_bound⟩ :=
      hnz F A₀ (2 * K) hA₀_ne h0_not h2K hsum₀ hprod₀
    refine ⟨A', hA'A₀.trans hA₀_sub, hA'_ne, ?_, ?_⟩
    · have hrpow : (2 * K) ^ (-C₀) = (2 : ℝ) ^ (-C₀) * K ^ (-C₀) :=
        Real.mul_rpow (by norm_num) hKpos.le
      have h2m : (2 : ℝ) ^ (-C₀ - 1) = (2 : ℝ) ^ (-C₀) / 2 := by
        rw [sub_eq_add_neg, Real.rpow_add (by norm_num)]
        have h21 : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by
          rw [Real.rpow_neg (by norm_num)]; norm_num
        rw [h21]; ring
      have hc_le : c ≤ c₀ * (2 : ℝ) ^ (-C₀ - 1) := min_le_right _ _
      calc c * K ^ (-C₀) * (A.card : ℝ)
          ≤ (c₀ * (2 : ℝ) ^ (-C₀ - 1)) * K ^ (-C₀) * (2 * (A₀.card : ℝ)) := by gcongr
        _ = c₀ * ((2 : ℝ) ^ (-C₀) * K ^ (-C₀)) * (A₀.card : ℝ) := by
              rw [h2m]; ring
        _ = c₀ * (2 * K) ^ (-C₀) * (A₀.card : ℝ) := by rw [hrpow]
        _ ≤ (A'.card : ℝ) := hA'_size
    · have hrpow : (2 * K) ^ C₀ = (2 : ℝ) ^ C₀ * K ^ C₀ :=
        Real.mul_rpow (by norm_num) hKpos.le
      have hC'_le : C'₀ * (2 : ℝ) ^ C₀ ≤ C' := le_max_right _ _
      calc ((Specs.MainStatement.sumset
            (Specs.MainStatement.prodset A' A')
            ((Specs.MainStatement.prodset A' A').image (-·))).card : ℝ)
          ≤ C'₀ * (2 * K) ^ C₀ * (A'.card : ℝ) := hA'_bound
        _ = (C'₀ * (2 : ℝ) ^ C₀) * K ^ C₀ * (A'.card : ℝ) := by rw [hrpow]; ring
        _ ≤ C' * K ^ C₀ * (A'.card : ℝ) := by gcongr

end Impl.SumProduct.PolynomialEstimate
