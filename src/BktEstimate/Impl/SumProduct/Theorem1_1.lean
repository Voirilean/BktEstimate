import BktEstimate.Specs.MainStatement
import BktEstimate.Specs.CombinatoricsHelpers
import BktEstimate.Impl.Combinatorics.SumsetFoundations
import BktEstimate.Impl.SumProduct.PolynomialEstimate
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Impl.SumProduct.Theorem1_1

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

private lemma sumset_nonempty {α : Type*} [Add α] [DecidableEq α] {A B : Finset α}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    (Specs.MainStatement.sumset A B).Nonempty := by
  rcases hA with ⟨a, ha⟩
  rcases hB with ⟨b, hb⟩
  exact ⟨a + b, Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩⟩

private lemma card_le_sumset_left {α : Type*} [AddCommGroup α] [DecidableEq α]
    (A B : Finset α) (hB : B.Nonempty) :
    A.card ≤ (Specs.MainStatement.sumset A B).card := by
  rcases hB with ⟨b, hb⟩
  have hinj : Function.Injective (fun a : α => a + b) := fun x y h => add_right_cancel h
  calc
    A.card = (A.image (fun a => a + b)).card := (Finset.card_image_of_injective A hinj).symm
    _ ≤ (Specs.MainStatement.sumset A B).card := by
      apply Finset.card_le_card
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩

/-- Linear span of `B^k` with coefficient vector `ξ : Fin k → F`. -/
private def linSpanFinset {F : Type*} [CommRing F] [DecidableEq F] (B : Finset F) :
    (k : ℕ) → (Fin k → F) → Finset F
  | 0, _ => {0}
  | k + 1, ξ =>
    Specs.MainStatement.sumset (B.image (fun b => b * ξ 0)) (linSpanFinset B k (Fin.tail ξ))

private lemma mem_linSpanFinset {F : Type*} [CommRing F] [DecidableEq F] (B : Finset F) :
    ∀ (k : ℕ) (ξ : Fin k → F) (x : F),
      x ∈ linSpanFinset B k ξ ↔ ∃ a : Fin k → F, (∀ i, a i ∈ B) ∧ (∑ i : Fin k, a i * ξ i) = x
  | 0, _, x => by
    simp only [linSpanFinset, Finset.mem_singleton, Finset.univ_eq_empty, Finset.sum_empty]
    constructor
    · rintro rfl
      exact ⟨Fin.elim0, fun i => i.elim0, rfl⟩
    · rintro ⟨_, _, rfl⟩
      rfl
  | k + 1, ξ, x => by
    simp only [linSpanFinset, Specs.MainStatement.sumset, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨b, hb, rfl⟩, hv⟩, rfl⟩
      rcases (mem_linSpanFinset B k (Fin.tail ξ) v).mp hv with ⟨a, ha, rfl⟩
      refine ⟨Fin.cons b a, ?_, ?_⟩
      · intro i
        exact Fin.cases hb ha i
      · rw [Fin.sum_univ_succ]
        simp [Fin.tail]
    · rintro ⟨a, ha, rfl⟩
      refine ⟨(a 0 * ξ 0, ∑ i : Fin k, a i.succ * ξ i.succ), ⟨⟨a 0, ha 0, rfl⟩, ?_⟩, ?_⟩
      · exact (mem_linSpanFinset B k (Fin.tail ξ) _).mpr ⟨Fin.tail a, fun i => ha i.succ, rfl⟩
      · rw [Fin.sum_univ_succ]

private lemma linSpanFinset_nonempty {F : Type*} [CommRing F] [DecidableEq F] {B : Finset F}
    (hB : B.Nonempty) : ∀ (k : ℕ) (ξ : Fin k → F), (linSpanFinset B k ξ).Nonempty
  | 0, _ => ⟨0, by simp [linSpanFinset]⟩
  | k + 1, ξ => sumset_nonempty (hB.image _) (linSpanFinset_nonempty hB k (Fin.tail ξ))

private lemma linSpanFinset_one {F : Type*} [CommRing F] [DecidableEq F] (B : Finset F) (c : F) :
    linSpanFinset B 1 (fun _ => c) = B.image (c * ·) := by
  ext x
  rw [mem_linSpanFinset]
  simp only [Finset.mem_image, Fin.sum_univ_one]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a 0, ha 0, mul_comm c (a 0)⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨fun _ => b, fun _ => hb, mul_comm b c⟩

private lemma linSpanFinset_one_one {F : Type*} [CommRing F] [DecidableEq F] (B : Finset F) :
    linSpanFinset B 1 (fun _ => 1) = B := by
  rw [linSpanFinset_one]
  ext x
  simp

private lemma linSpanFinset_sumset {F : Type*} [CommRing F] [DecidableEq F] (B : Finset F)
    (m n : ℕ) (ξ₁ : Fin m → F) (ξ₂ : Fin n → F) :
    Specs.MainStatement.sumset (linSpanFinset B m ξ₁) (linSpanFinset B n ξ₂) =
      linSpanFinset B (m + n) (Fin.append ξ₁ ξ₂) := by
  ext z
  simp only [Specs.MainStatement.sumset, Finset.mem_image, Finset.mem_product, mem_linSpanFinset]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨⟨a₁, ha₁, rfl⟩, ⟨a₂, ha₂, rfl⟩⟩, rfl⟩
    refine ⟨Fin.append a₁ a₂, ?_, ?_⟩
    · intro k
      refine Fin.addCases (motive := fun x => Fin.append a₁ a₂ x ∈ B)
        (fun i => by simpa [Fin.append_left] using ha₁ i)
        (fun j => by simpa [Fin.append_right] using ha₂ j) k
    · rw [Fin.sum_univ_add]
      simp [Fin.append_left, Fin.append_right]
  · rintro ⟨a, ha, rfl⟩
    refine ⟨(∑ i : Fin m, a (Fin.castAdd n i) * ξ₁ i,
             ∑ j : Fin n, a (Fin.natAdd m j) * ξ₂ j),
      ⟨⟨fun i => a (Fin.castAdd n i), fun i => ha _, rfl⟩,
       ⟨fun j => a (Fin.natAdd m j), fun j => ha _, rfl⟩⟩, ?_⟩
    rw [Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]

/-- Existence of a linear surjection `B^k → F`. -/
private def HasLinearSurjection {F : Type*} [CommRing F] (B : Finset F) (k : ℕ) : Prop :=
  ∃ ξ : Fin k → F, ∀ y : F, ∃ a : Fin k → F, (∀ i, a i ∈ B) ∧ (∑ i : Fin k, a i * ξ i) = y

private lemma hasLinearSurjection_mono {F : Type*} [CommRing F] {B B' : Finset F} {k : ℕ}
    (hsub : B ⊆ B') (h : HasLinearSurjection B k) : HasLinearSurjection B' k := by
  rcases h with ⟨ξ, hξ⟩
  refine ⟨ξ, fun y => ?_⟩
  rcases hξ y with ⟨a, ha, hy⟩
  exact ⟨a, fun i => hsub (ha i), hy⟩

private lemma hasLinearSurjection_of_linSpan_card_ge {q : ℕ} [Fact q.Prime]
    (B : Finset (ZMod q)) (k : ℕ) (ξ : Fin k → ZMod q)
    (hcard : q ≤ (linSpanFinset B k ξ).card) : HasLinearSurjection B k := by
  haveI : NeZero q := ⟨(Fact.out : Nat.Prime q).ne_zero⟩
  have huniv : linSpanFinset B k ξ = Finset.univ := by
    apply Finset.eq_univ_of_card
    have hle : (linSpanFinset B k ξ).card ≤ q := by
      calc (linSpanFinset B k ξ).card ≤ (Finset.univ : Finset (ZMod q)).card :=
            Finset.card_le_univ _
        _ = q := by rw [Finset.card_univ, ZMod.card]
    rw [ZMod.card]
    omega
  refine ⟨ξ, fun y => ?_⟩
  have hy : y ∈ linSpanFinset B k ξ := by rw [huniv]; exact Finset.mem_univ y
  exact (mem_linSpanFinset B k ξ y).mp hy

private lemma card_ge_of_hasLinearSurjection_one {q : ℕ} [Fact q.Prime]
    (B : Finset (ZMod q)) (h : HasLinearSurjection B 1) : q ≤ B.card := by
  haveI : NeZero q := ⟨(Fact.out : Nat.Prime q).ne_zero⟩
  rcases h with ⟨ξ, hξ⟩
  have huniv : (Finset.univ : Finset (ZMod q)) ⊆ B.image (fun b => b * ξ 0) := by
    intro y _
    rcases hξ y with ⟨a, ha, ha_eq⟩
    simp only [Fin.sum_univ_one] at ha_eq
    exact Finset.mem_image.mpr ⟨a 0, ha 0, ha_eq⟩
  calc
    q = (Finset.univ : Finset (ZMod q)).card := by simp [ZMod.card]
    _ ≤ (B.image (fun b => b * ξ 0)).card := Finset.card_le_card huniv
    _ ≤ B.card := Finset.card_image_le

/-- Iterated Lemma 2.1 dilation step. -/
private lemma iter_dilation_step {q : ℕ} [Fact q.Prime] (B : Finset (ZMod q)) (hB : B.Nonempty) :
    ∀ m : ℕ, ∃ ξ : Fin (m + 1) → ZMod q,
      (q : ℝ) / 10 ≤ ((linSpanFinset B (m + 1) ξ).card : ℝ) ∨
      (B.card : ℝ) * ((B.card : ℝ) / 2) ^ m ≤ ((linSpanFinset B (m + 1) ξ).card : ℝ)
  | 0 => by
    refine ⟨fun _ => 1, Or.inr ?_⟩
    rw [linSpanFinset_one_one, pow_zero, mul_one]
  | m + 1 => by
    rcases iter_dilation_step B hB m with ⟨ξ, hξ⟩
    set S := linSpanFinset B (m + 1) ξ
    have hS : S.Nonempty := linSpanFinset_nonempty hB (m + 1) ξ
    by_cases hbig : (q : ℝ) / 10 ≤ (S.card : ℝ)
    · refine ⟨Fin.append ξ (fun _ => (1 : ZMod q)), Or.inl ?_⟩
      change (q : ℝ) / 10 ≤ ((linSpanFinset B (m + 1 + 1) (Fin.append ξ (fun _ => 1))).card : ℝ)
      rw [← linSpanFinset_sumset, linSpanFinset_one]
      have hle : S.card ≤ (Specs.MainStatement.sumset S (B.image (1 * ·))).card :=
        card_le_sumset_left S (B.image (1 * ·)) (hB.image _)
      exact le_trans hbig (Nat.cast_le.mpr hle)
    · have hsmall : (S.card : ℝ) < (q : ℝ) / 10 := lt_of_not_ge hbig
      rcases Impl.Combinatorics.SumsetFoundations.dilation_sumset_lower_bound S B hS hB with
        ⟨c, _, hc⟩
      have hcard_eq : Fintype.card (ZMod q) = q := by
        haveI : NeZero q := ⟨(Fact.out : Nat.Prime q).ne_zero⟩
        exact ZMod.card q
      rw [hcard_eq] at hc
      let ξ' : Fin (m + 1 + 1) → ZMod q := Fin.append ξ (fun _ => c)
      have hS'_eq : linSpanFinset B (m + 1 + 1) ξ' =
          Specs.MainStatement.sumset S (B.image (c * ·)) := by
        rw [← linSpanFinset_sumset, linSpanFinset_one]
      refine ⟨ξ', ?_⟩
      rw [hS'_eq]
      by_cases hhit : (q : ℝ) / 10 ≤ ((Specs.MainStatement.sumset S (B.image (c * ·))).card : ℝ)
      · exact Or.inl hhit
      · right
        have hlt : ((Specs.MainStatement.sumset S (B.image (c * ·))).card : ℝ) < (q : ℝ) / 10 :=
          lt_of_not_ge hhit
        have hmin : ((S.card : ℝ) * (B.card : ℝ) / 2) ≤
            ((Specs.MainStatement.sumset S (B.image (c * ·))).card : ℝ) := by
          rcases le_total ((S.card : ℝ) * (B.card : ℝ) / 2) ((q : ℝ) / 10) with h1 | h2
          · rwa [min_eq_left h1] at hc
          · rw [min_eq_right h2] at hc
            linarith
        rcases hξ with hq | hpow
        · exact absurd hq (not_le_of_gt hsmall)
        · calc
            (B.card : ℝ) * ((B.card : ℝ) / 2) ^ (m + 1)
                = ((B.card : ℝ) * ((B.card : ℝ) / 2) ^ m) * ((B.card : ℝ) / 2) := by ring
            _ ≤ (S.card : ℝ) * ((B.card : ℝ) / 2) := by
              apply mul_le_mul_of_nonneg_right hpow
              positivity
            _ = (S.card : ℝ) * (B.card : ℝ) / 2 := by ring
            _ ≤ ((Specs.MainStatement.sumset S (B.image (c * ·))).card : ℝ) := hmin

/-- Repeated self-sumset via Cauchy-Davenport in `ZMod q`. -/
private def iterSelfSum {α : Type*} [Add α] [DecidableEq α] (S : Finset α) : ℕ → Finset α
  | 0 => S
  | r + 1 => Specs.MainStatement.sumset (iterSelfSum S r) S

private lemma iterSelfSum_nonempty {α : Type*} [Add α] [DecidableEq α] {S : Finset α}
    (hS : S.Nonempty) : ∀ r : ℕ, (iterSelfSum S r).Nonempty
  | 0 => hS
  | r + 1 => sumset_nonempty (iterSelfSum_nonempty hS r) hS

private lemma linSpanFinset_cast {F : Type*} [CommRing F] [DecidableEq F] (B : Finset F)
    {m n : ℕ} (h : m = n) (ξ : Fin m → F) :
    linSpanFinset B m ξ = linSpanFinset B n (fun i => ξ (Fin.cast h.symm i)) := by
  subst h
  rfl

private lemma iterSelfSum_linSpan {F : Type*} [CommRing F] [DecidableEq F] (B : Finset F)
    (k₁ : ℕ) (ξ : Fin k₁ → F) :
    ∀ r : ℕ, ∃ η : Fin ((r + 1) * k₁) → F,
      iterSelfSum (linSpanFinset B k₁ ξ) r = linSpanFinset B ((r + 1) * k₁) η
  | 0 => by
    have h0 : k₁ = (0 + 1) * k₁ := (one_mul k₁).symm
    refine ⟨fun i => ξ (Fin.cast h0.symm i), ?_⟩
    exact linSpanFinset_cast B h0 ξ
  | r + 1 => by
    rcases iterSelfSum_linSpan B k₁ ξ r with ⟨η, hη⟩
    have hmul : (r + 1) * k₁ + k₁ = (r + 1 + 1) * k₁ := by ring
    refine ⟨fun i => (Fin.append η ξ) (Fin.cast hmul.symm i), ?_⟩
    simp only [iterSelfSum, hη, linSpanFinset_sumset]
    exact linSpanFinset_cast B hmul (Fin.append η ξ)

private lemma cauchy_davenport_iter {q : ℕ} [Fact q.Prime] (S : Finset (ZMod q)) (hS : S.Nonempty) :
    ∀ r : ℕ, min q ((r + 1) * S.card - r) ≤ (iterSelfSum S r).card
  | 0 => by
    simp [iterSelfSum]
  | r + 1 => by
    have ih := cauchy_davenport_iter S hS r
    have hcd := ZMod.cauchy_davenport (Fact.out : Nat.Prime q) (iterSelfSum_nonempty hS r) hS
    have hEq : (iterSelfSum S (r + 1)).card = (iterSelfSum S r + S).card := by
      simp [iterSelfSum, sumset_eq_add]
    rw [hEq]
    have hSpos : 1 ≤ S.card := hS.card_pos
    let prod := (r + 1) * S.card
    have hmul : r ≤ prod := Nat.le_trans (by omega) (Nat.le_mul_of_pos_right (r + 1) hSpos)
    have hprod_eq : (r + 1 + 1) * S.card = prod + S.card := by
      dsimp [prod]; ring
    rw [hprod_eq]
    rcases le_total q (prod - r) with hq | hsmall
    · rw [min_eq_left hq] at ih
      have hmin : q ≤ (iterSelfSum S r).card + S.card - 1 := by omega
      exact le_trans (min_le_left _ _) (le_trans (le_min (le_refl q) hmin) hcd)
    · rw [min_eq_right hsmall] at ih
      have h1 : prod + S.card - (r + 1) ≤ (iterSelfSum S r).card + S.card - 1 := by
        omega
      exact le_trans (min_le_min (le_refl q) h1) hcd

/-- Lemma 4.1: If `|B| ≥ q^(δ/2)`, `|B|/2 ≥ q^(δ/3)`, and `q ≥ 55`, then `HasLinearSurjection B k`
where `k = 12 * (Nat.ceil (3 / δ) + 1)`. -/
private lemma lemma_4_1 {q : ℕ} [Fact q.Prime] (B : Finset (ZMod q)) (δ : ℝ) (hδ : 0 < δ)
    (hq55 : (55 : ℝ) ≤ (q : ℝ))
    (hB1 : (q : ℝ) ^ (δ / 2) ≤ (B.card : ℝ))
    (hB2 : (q : ℝ) ^ (δ / 3) ≤ (B.card : ℝ) / 2) :
    HasLinearSurjection B (12 * (Nat.ceil (3 / δ) + 1)) := by
  set m := Nat.ceil (3 / δ)
  have hm_ge : 3 / δ ≤ (m : ℝ) := Nat.le_ceil (3 / δ)
  have hBne : B.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero] at hB1
    have hpos : (0 : ℝ) < (q : ℝ) ^ (δ / 2) := Real.rpow_pos_of_pos (by linarith) _
    linarith
  rcases iter_dilation_step B hBne m with ⟨ξ, hξ⟩
  set S := linSpanFinset B (m + 1) ξ
  have hS_ge : (q : ℝ) / 10 ≤ (S.card : ℝ) := by
    rcases hξ with hq | hpow
    · exact hq
    · exfalso
      have hq1 : (1 : ℝ) < (q : ℝ) := by linarith
      have hm_mul : (1 : ℝ) ≤ (m : ℝ) * (δ / 3) := by
        have h := mul_le_mul_of_nonneg_right hm_ge (by linarith : 0 ≤ δ / 3)
        have h3 : (3 / δ) * (δ / 3) = 1 := by field_simp
        linarith
      have hpow1 : (q : ℝ) ^ (δ / 2) * (q : ℝ) ^ ((m : ℝ) * (δ / 3)) ≤ (S.card : ℝ) := by
        calc
          (q : ℝ) ^ (δ / 2) * (q : ℝ) ^ ((m : ℝ) * (δ / 3))
              = (q : ℝ) ^ (δ / 2) * ((q : ℝ) ^ (δ / 3)) ^ m := by
                rw [mul_comm (m : ℝ) (δ / 3), Real.rpow_mul (by linarith), Real.rpow_natCast]
          _ ≤ (B.card : ℝ) * ((B.card : ℝ) / 2) ^ m := by
                apply mul_le_mul hB1 (pow_le_pow_left₀ (by positivity) hB2 m) (by positivity) (by positivity)
          _ ≤ (S.card : ℝ) := hpow
      have hpow2 : (q : ℝ) < (q : ℝ) ^ (δ / 2) * (q : ℝ) ^ ((m : ℝ) * (δ / 3)) := by
        rw [← Real.rpow_add (by linarith)]
        have hexp : 1 < δ / 2 + (m : ℝ) * (δ / 3) := by linarith
        calc
          (q : ℝ) = (q : ℝ) ^ (1 : ℝ) := (Real.rpow_one q).symm
          _ < (q : ℝ) ^ (δ / 2 + (m : ℝ) * (δ / 3)) :=
            Real.rpow_lt_rpow_of_exponent_lt hq1 hexp
      have hSle : (S.card : ℝ) ≤ (q : ℝ) := by
        haveI : NeZero q := ⟨(Fact.out : Nat.Prime q).ne_zero⟩
        exact_mod_cast (calc S.card ≤ (Finset.univ : Finset (ZMod q)).card := Finset.card_le_univ _
          _ = q := ZMod.card q)
      linarith
  have hS_ne : S.Nonempty := linSpanFinset_nonempty hBne (m + 1) ξ
  have hcd := cauchy_davenport_iter S hS_ne 11
  have h12 : q ≤ 12 * S.card - 11 := by
    have hreal : (q : ℝ) ≤ 12 * (S.card : ℝ) - 11 := by linarith
    have hle11 : 11 ≤ 12 * S.card := by
      have : (1 : ℝ) ≤ (S.card : ℝ) := by linarith
      have : 1 ≤ S.card := by exact_mod_cast this
      omega
    zify [hle11]
    exact_mod_cast hreal
  have hcard11 : q ≤ (iterSelfSum S 11).card := by
    rw [min_eq_left h12] at hcd
    exact hcd
  rcases iterSelfSum_linSpan B (m + 1) ξ 11 with ⟨η, hη⟩
  rw [hη] at hcard11
  exact hasLinearSurjection_of_linSpan_card_ge B (12 * (m + 1)) η hcard11

/-- Substitution into a `PolyExpr`. -/
private def substPoly {m n : ℕ} (p : Specs.CombinatoricsHelpers.PolyExpr m)
    (g : Fin m → Specs.CombinatoricsHelpers.PolyExpr n) : Specs.CombinatoricsHelpers.PolyExpr n :=
  match p with
  | .var i => g i
  | .zero => .zero
  | .one => .one
  | .add p₁ p₂ => .add (substPoly p₁ g) (substPoly p₂ g)
  | .sub p₁ p₂ => .sub (substPoly p₁ g) (substPoly p₂ g)
  | .mul p₁ p₂ => .mul (substPoly p₁ g) (substPoly p₂ g)

private lemma evalPoly_substPoly {m n : ℕ} {F : Type*} [Ring F]
    (x : Fin n → F) (p : Specs.CombinatoricsHelpers.PolyExpr m)
    (g : Fin m → Specs.CombinatoricsHelpers.PolyExpr n) :
    Specs.CombinatoricsHelpers.evalPoly x (substPoly p g) =
      Specs.CombinatoricsHelpers.evalPoly (fun i => Specs.CombinatoricsHelpers.evalPoly x (g i)) p := by
  induction p with
  | var i => rfl
  | zero => rfl
  | one => rfl
  | add p₁ p₂ ih₁ ih₂ => simp [substPoly, Specs.CombinatoricsHelpers.evalPoly, ih₁, ih₂]
  | sub p₁ p₂ ih₁ ih₂ => simp [substPoly, Specs.CombinatoricsHelpers.evalPoly, ih₁, ih₂]
  | mul p₁ p₂ ih₁ ih₂ => simp [substPoly, Specs.CombinatoricsHelpers.evalPoly, ih₁, ih₂]

/-- One rank-reduction polynomial `x₀ * (x₁ - x₂) - x₃ * (x₄ - x₅)`. -/
private def stepPoly : Specs.CombinatoricsHelpers.PolyExpr 6 :=
  .sub (.mul (.var 0) (.sub (.var 1) (.var 2)))
       (.mul (.var 3) (.sub (.var 4) (.var 5)))

private lemma evalPoly_stepPoly {F : Type*} [Ring F] (x : Fin 6 → F) :
    Specs.CombinatoricsHelpers.evalPoly x stepPoly =
      x 0 * (x 1 - x 2) - x 3 * (x 4 - x 5) := rfl

private def stepCompose {n : ℕ} (p : Specs.CombinatoricsHelpers.PolyExpr n) :
    Specs.CombinatoricsHelpers.PolyExpr (6 * n) :=
  substPoly stepPoly (fun i => substPoly p (fun j => .var (finProdFinEquiv (i, j))))

private lemma evalPolySet_stepPoly_subset_stepCompose {n : ℕ} (F : Type*) [Field F] [DecidableEq F]
    (A : Finset F) (p : Specs.CombinatoricsHelpers.PolyExpr n) :
    Specs.CombinatoricsHelpers.evalPolySet F (Specs.CombinatoricsHelpers.evalPolySet F A p) stepPoly ⊆
      Specs.CombinatoricsHelpers.evalPolySet F A (stepCompose p) := by
  classical
  intro z hz
  simp only [Specs.CombinatoricsHelpers.evalPolySet, Finset.mem_image, Fintype.mem_piFinset] at hz ⊢
  rcases hz with ⟨y, hy, rfl⟩
  choose X hXA hXp using fun i : Fin 6 => hy i
  let X' : Fin (6 * n) → F := fun idx =>
    let ij := finProdFinEquiv.symm idx
    X ij.1 ij.2
  refine ⟨X', fun idx => hXA _ _, ?_⟩
  rw [stepCompose, evalPoly_substPoly]
  congr 1
  ext i
  rw [evalPoly_substPoly]
  rw [← hXp i]
  congr 1
  ext j
  simp only [X', Equiv.symm_apply_apply, Specs.CombinatoricsHelpers.evalPoly]

private def iterPoly : ℕ → (n : ℕ) → Specs.CombinatoricsHelpers.PolyExpr n →
    Σ m : ℕ, Specs.CombinatoricsHelpers.PolyExpr m
  | 0, n, p => ⟨n, p⟩
  | r + 1, n, p => iterPoly r (6 * n) (stepCompose p)

private lemma evalPolySet_var0 {F : Type*} [Field F] [DecidableEq F] (A : Finset F) :
    Specs.CombinatoricsHelpers.evalPolySet F A (.var 0 : Specs.CombinatoricsHelpers.PolyExpr 1) = A := by
  classical
  ext x
  simp only [Specs.CombinatoricsHelpers.evalPolySet, Finset.mem_image, Fintype.mem_piFinset,
    Specs.CombinatoricsHelpers.evalPoly]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact hf 0
  · intro hx
    exact ⟨fun _ => x, fun _ => hx, rfl⟩

/-- Lemma 4.2: Rank reduction from `B^(k + 1)` to `(evalPolySet B stepPoly)^k` for `k ≥ 1`. -/
private lemma lemma_4_2 {q : ℕ} [Fact q.Prime] (B : Finset (ZMod q)) (k : ℕ) (hk : 1 ≤ k)
    (hsurj : HasLinearSurjection B (k + 1)) :
    HasLinearSurjection (Specs.CombinatoricsHelpers.evalPolySet (ZMod q) B stepPoly) k := by
  have hqPrime : Nat.Prime q := Fact.out
  haveI : NeZero q := ⟨hqPrime.ne_zero⟩
  rcases hsurj with ⟨ξ, hξ⟩
  let φ : (Fin (k + 1) → {x : ZMod q // x ∈ B}) → ZMod q :=
    fun a => ∑ i : Fin (k + 1), (a i : ZMod q) * ξ i
  have hφ_surj : Function.Surjective φ := by
    intro y
    rcases hξ y with ⟨a, ha, rfl⟩
    exact ⟨fun i => ⟨a i, ha i⟩, rfl⟩
  have hcard_ne : Fintype.card (Fin (k + 1) → {x : ZMod q // x ∈ B}) ≠ Fintype.card (ZMod q) := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, ZMod.card]
    intro heq
    have hdvd : B.card ∣ q := by
      have hpow_dvd : B.card ∣ B.card ^ (k + 1) := dvd_pow_self B.card (Nat.succ_ne_zero k)
      rwa [heq] at hpow_dvd
    rcases (Nat.dvd_prime hqPrime).mp hdvd with h1 | hq
    · rw [h1, one_pow] at heq
      have := hqPrime.two_le
      omega
    · rw [hq] at heq
      have h2q : q < q ^ (k + 1) := by
        have hk2 : 2 ≤ k + 1 := by omega
        calc q = q ^ 1 := (pow_one q).symm
          _ < q ^ (k + 1) := Nat.pow_lt_pow_right hqPrime.one_lt (by omega)
      omega
  have hnot_inj : ¬ Function.Injective φ := by
    intro hinj
    have hcard_eq := Fintype.card_of_bijective ⟨hinj, hφ_surj⟩
    exact hcard_ne hcard_eq
  rw [Function.not_injective_iff] at hnot_inj
  rcases hnot_inj with ⟨b, b', hφeq, hne⟩
  have hex : ∃ j₀ : Fin (k + 1), (b j₀ : ZMod q) ≠ (b' j₀ : ZMod q) := by
    by_contra hall
    push_neg at hall
    apply hne
    ext i
    exact hall i
  rcases hex with ⟨j₀, hj₀⟩
  let d : ZMod q := (b j₀ : ZMod q) - (b' j₀ : ZMod q)
  have hd : d ≠ 0 := sub_ne_zero.mpr hj₀
  have hdiff0 : ∑ i : Fin (k + 1), ((b i : ZMod q) - (b' i : ZMod q)) * ξ i = 0 := by
    have hsum : (∑ i : Fin (k + 1), (b i : ZMod q) * ξ i) =
        ∑ i : Fin (k + 1), (b' i : ZMod q) * ξ i := hφeq
    calc
      ∑ i : Fin (k + 1), ((b i : ZMod q) - (b' i : ZMod q)) * ξ i
          = (∑ i, (b i : ZMod q) * ξ i) - ∑ i, (b' i : ZMod q) * ξ i := by
            simp [sub_mul, Finset.sum_sub_distrib]
      _ = 0 := sub_eq_zero.mpr hsum
  have hdξ : d * ξ j₀ =
      - ∑ j : Fin k, ((b (j₀.succAbove j) : ZMod q) - (b' (j₀.succAbove j) : ZMod q)) *
          ξ (j₀.succAbove j) := by
    rw [Fin.sum_univ_succAbove _ j₀] at hdiff0
    exact eq_neg_of_add_eq_zero_left hdiff0
  refine ⟨fun j => ξ (j₀.succAbove j), fun y => ?_⟩
  rcases hξ (d⁻¹ * y) with ⟨a, ha, ha_eq⟩
  let c : Fin k → ZMod q := fun j =>
    a (j₀.succAbove j) * d - a j₀ * ((b (j₀.succAbove j) : ZMod q) - (b' (j₀.succAbove j) : ZMod q))
  refine ⟨c, ?_, ?_⟩
  · intro j
    classical
    simp only [Specs.CombinatoricsHelpers.evalPolySet, Finset.mem_image, Fintype.mem_piFinset]
    let tup : Fin 6 → ZMod q :=
      ![a (j₀.succAbove j), (b j₀ : ZMod q), (b' j₀ : ZMod q),
        a j₀, (b (j₀.succAbove j) : ZMod q), (b' (j₀.succAbove j) : ZMod q)]
    refine ⟨tup, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [tup, ha, Finset.mem_coe]
      all_goals exact Subtype.coe_prop _
    · rw [evalPoly_stepPoly]
      rfl
  · have hsub1 : ∑ j : Fin k, c j * ξ (j₀.succAbove j) =
        (∑ j : Fin k, a (j₀.succAbove j) * (d * ξ (j₀.succAbove j))) -
        a j₀ * ∑ j : Fin k, ((b (j₀.succAbove j) : ZMod q) - (b' (j₀.succAbove j) : ZMod q)) *
          ξ (j₀.succAbove j) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [c]
      ring
    calc
      ∑ j : Fin k, c j * ξ (j₀.succAbove j)
          = (∑ j : Fin k, a (j₀.succAbove j) * (d * ξ (j₀.succAbove j))) -
            a j₀ * ∑ j : Fin k, ((b (j₀.succAbove j) : ZMod q) - (b' (j₀.succAbove j) : ZMod q)) *
              ξ (j₀.succAbove j) := hsub1
      _ = (∑ j : Fin k, a (j₀.succAbove j) * (d * ξ (j₀.succAbove j))) + a j₀ * (d * ξ j₀) := by
            rw [hdξ, mul_neg, ← sub_eq_add_neg]
      _ = d * ∑ i : Fin (k + 1), a i * ξ i := by
            rw [Finset.mul_sum]
            have hcomm : ∑ i : Fin (k + 1), d * (a i * ξ i) =
                ∑ i : Fin (k + 1), a i * (d * ξ i) := by
              apply Finset.sum_congr rfl; intro i _; ring
            rw [hcomm, Fin.sum_univ_succAbove (fun i => a i * (d * ξ i)) j₀]
            ring
      _ = d * (d⁻¹ * y) := by rw [ha_eq]
      _ = y := by rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]

private lemma reduce_rank_iter {q : ℕ} [Fact q.Prime] (A : Finset (ZMod q)) :
    ∀ (r : ℕ) (n : ℕ) (p : Specs.CombinatoricsHelpers.PolyExpr n),
      HasLinearSurjection (Specs.CombinatoricsHelpers.evalPolySet (ZMod q) A p) (r + 1) →
      HasLinearSurjection (Specs.CombinatoricsHelpers.evalPolySet (ZMod q) A (iterPoly r n p).2) 1
  | 0, _, _, h => h
  | r + 1, n, p, h => by
    have hstep : HasLinearSurjection
        (Specs.CombinatoricsHelpers.evalPolySet (ZMod q)
          (Specs.CombinatoricsHelpers.evalPolySet (ZMod q) A p) stepPoly) (r + 1) :=
      lemma_4_2 _ (r + 1) (Nat.succ_pos r) h
    have hsub : HasLinearSurjection
        (Specs.CombinatoricsHelpers.evalPolySet (ZMod q) A (stepCompose p)) (r + 1) :=
      hasLinearSurjection_mono (evalPolySet_stepPoly_subset_stepCompose (ZMod q) A p) hstep
    exact reduce_rank_iter A r (6 * n) (stepCompose p) hsub

/-- Theorem 1.1 (Bourgain-Katz-Tao sum-product estimate in `Z/qZ`). -/
theorem theorem1_1 : Specs.MainStatement.Theorem1_1_Prop := by
  intro δ hδ
  by_cases hδhalf : (1 : ℝ) / 2 ≤ δ
  · refine ⟨1, 1, one_pos, one_pos, ?_⟩
    intro q hq A hlow hhigh
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by
      have := (Fact.out : Nat.Prime q).two_le
      exact_mod_cast this
    have hqge : (q : ℝ) ^ (1 - δ) ≤ (q : ℝ) ^ δ :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    linarith
  · have hδ_lt : δ < 1 / 2 := lt_of_not_ge hδhalf
    rcases Impl.SumProduct.PolynomialEstimate.katz_tao_lemma_2_4 with
      ⟨c₀, C₀, C'₀, hc₀, hC₀, hC'₀, hKT⟩
    set m₁ : ℕ := Nat.ceil (3 / δ)
    set k₁ : ℕ := m₁ + 1
    set k : ℕ := 12 * k₁
    have hk_pos : 1 ≤ k := by
      have : 1 ≤ k₁ := Nat.succ_pos m₁
      omega
    set P_pair := iterPoly (k - 1) 1 (.var 0)
    rcases Impl.SumProduct.PolynomialEstimate.iterated_poly_estimate P_pair.1 P_pair.2 with
      ⟨C_p, hCp, hPoly⟩
    set E : ℝ := C₀ * C_p
    have hE : 0 < E := mul_pos hC₀ hCp
    set M : ℝ := C_p * (max 1 C'₀) ^ C_p
    have hM : 0 < M := mul_pos hCp (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 C'₀)) C_p)
    set ε : ℝ := min (1 / (4 * C₀)) (δ / (2 * E))
    have hε : 0 < ε := lt_min (by positivity) (by positivity)
    have hC₀ε : C₀ * ε ≤ 1 / 4 := by
      calc C₀ * ε ≤ C₀ * (1 / (4 * C₀)) := mul_le_mul_of_nonneg_left (min_le_left _ _) (le_of_lt hC₀)
        _ = 1 / 4 := by field_simp; ring
    have hEε : E * ε ≤ δ / 2 := by
      calc E * ε ≤ E * (δ / (2 * E)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hE)
        _ = δ / 2 := by field_simp; ring
    set Q₀ : ℝ := max 55 (max ((max 1 (2 / c₀)) ^ (12 / (5 * δ)))
      (max ((max 1 (1 / c₀)) ^ (4 / δ)) ((max 1 M) ^ (2 / δ))))
    have hQ₀_55 : (55 : ℝ) ≤ Q₀ := le_max_left _ _
    have hQ₀_pos : 0 < Q₀ := by linarith
    set c : ℝ := min 1 (Q₀ ^ (-ε))
    have hc_pos : 0 < c := lt_min one_pos (Real.rpow_pos_of_pos hQ₀_pos _)
    have hc_le_one : c ≤ 1 := min_le_left _ _
    have hc_le_Q₀ : c ≤ Q₀ ^ (-ε) := min_le_right _ _
    refine ⟨ε, c, hε, hc_pos, ?_⟩
    intro q hq A hlow hhigh
    have hqPrime : Nat.Prime q := Fact.out
    haveI : NeZero q := ⟨hqPrime.ne_zero⟩
    have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqPrime.two_le
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := le_trans one_le_two hq_ge2
    have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le zero_lt_one hq_ge1
    have hA_gt1 : (1 : ℝ) < (A.card : ℝ) := by
      have h1 : (1 : ℝ) < (q : ℝ) ^ δ := Real.one_lt_rpow (by linarith) hδ
      linarith
    have hA_pos : (0 : ℝ) < (A.card : ℝ) := lt_trans zero_lt_one hA_gt1
    have hAne : A.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      rw [h, Finset.card_empty, Nat.cast_zero] at hA_gt1
      linarith
    have hA_le_sum : (A.card : ℝ) ≤ ((Specs.MainStatement.sumset A A).card : ℝ) :=
      Nat.cast_le.mpr (card_le_sumset_left A A hAne)
    have hA_le_q : (A.card : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (calc A.card ≤ (Finset.univ : Finset (ZMod q)).card := Finset.card_le_univ _
        _ = q := ZMod.card q)
    by_cases hq_small : (q : ℝ) ≤ Q₀
    · have hA_le_Q₀ : (A.card : ℝ) ≤ Q₀ := le_trans hA_le_q hq_small
      have hrpow_le : (A.card : ℝ) ^ ε ≤ Q₀ ^ ε :=
        Real.rpow_le_rpow (by positivity) hA_le_Q₀ (le_of_lt hε)
      have hcA : c * (A.card : ℝ) ^ ε ≤ 1 := by
        calc c * (A.card : ℝ) ^ ε ≤ Q₀ ^ (-ε) * Q₀ ^ ε :=
              mul_le_mul hc_le_Q₀ hrpow_le (by positivity) (by positivity)
          _ = 1 := by rw [← Real.rpow_add hQ₀_pos, neg_add_cancel, Real.rpow_zero]
      calc c * (A.card : ℝ) ^ (1 + ε)
          = (c * (A.card : ℝ) ^ ε) * (A.card : ℝ) := by
            rw [Real.rpow_add (by linarith), Real.rpow_one]
            ring
        _ ≤ 1 * (A.card : ℝ) := mul_le_mul_of_nonneg_right hcA (by positivity)
        _ = (A.card : ℝ) := one_mul _
        _ ≤ ((Specs.MainStatement.sumset A A).card : ℝ) := hA_le_sum
        _ ≤ (max (Specs.MainStatement.sumset A A).card (Specs.MainStatement.prodset A A).card : ℝ) := by
            exact_mod_cast le_max_left _ _
    · have hQ₀_lt_q : Q₀ < (q : ℝ) := lt_of_not_ge hq_small
      have hq55 : (55 : ℝ) ≤ (q : ℝ) := le_trans hQ₀_55 (le_of_lt hQ₀_lt_q)
      by_contra hnot
      have hlt_max : (max (Specs.MainStatement.sumset A A).card
          (Specs.MainStatement.prodset A A).card : ℝ) < c * (A.card : ℝ) ^ (1 + ε) :=
        lt_of_not_ge hnot
      have hsum_lt : ((Specs.MainStatement.sumset A A).card : ℝ) < c * (A.card : ℝ) ^ (1 + ε) :=
        lt_of_le_of_lt (by exact_mod_cast le_max_left _ _) hlt_max
      have hprod_lt : ((Specs.MainStatement.prodset A A).card : ℝ) < c * (A.card : ℝ) ^ (1 + ε) :=
        lt_of_le_of_lt (by exact_mod_cast le_max_right _ _) hlt_max
      set K : ℝ := c * (A.card : ℝ) ^ ε
      have hK_eq : c * (A.card : ℝ) ^ (1 + ε) = K * (A.card : ℝ) := by
        rw [Real.rpow_add (by linarith), Real.rpow_one]
        ring
      rw [hK_eq] at hsum_lt hprod_lt
      have hK_ge1 : 1 ≤ K := by
        have hlt : 1 * (A.card : ℝ) < K * (A.card : ℝ) := by
          rw [one_mul]
          exact lt_of_le_of_lt hA_le_sum hsum_lt
        exact le_of_lt (lt_of_mul_lt_mul_right hlt (by positivity : (0 : ℝ) ≤ (A.card : ℝ)))
      have hK_le_Aε : K ≤ (A.card : ℝ) ^ ε := by
        calc K = c * (A.card : ℝ) ^ ε := rfl
          _ ≤ 1 * (A.card : ℝ) ^ ε := mul_le_mul_of_nonneg_right hc_le_one (by positivity)
          _ = (A.card : ℝ) ^ ε := one_mul _
      rcases hKT (ZMod q) A K hAne hK_ge1 (le_of_lt hsum_lt) (le_of_lt hprod_lt) with
        ⟨A', hA'sub, hA'ne, hA'card, hA'diff⟩
      have hK_neg : (A.card : ℝ) ^ (- (C₀ * ε)) ≤ K ^ (-C₀) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
        apply inv_anti₀ (Real.rpow_pos_of_pos (by positivity) C₀)
        calc K ^ C₀ ≤ ((A.card : ℝ) ^ ε) ^ C₀ :=
              Real.rpow_le_rpow (by positivity) hK_le_Aε (le_of_lt hC₀)
          _ = (A.card : ℝ) ^ (C₀ * ε) := by rw [← Real.rpow_mul (by positivity), mul_comm]
      have hA'low_A : c₀ * (A.card : ℝ) ^ (1 - C₀ * ε) ≤ (A'.card : ℝ) := by
        calc c₀ * (A.card : ℝ) ^ (1 - C₀ * ε)
            = c₀ * ((A.card : ℝ) ^ (- (C₀ * ε)) * (A.card : ℝ)) := by
              rw [sub_eq_add_neg, add_comm, Real.rpow_add (by linarith), Real.rpow_one]
          _ ≤ c₀ * (K ^ (-C₀) * (A.card : ℝ)) := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt hc₀)
              exact mul_le_mul_of_nonneg_right hK_neg (by positivity)
          _ = c₀ * K ^ (-C₀) * (A.card : ℝ) := by ring
          _ ≤ (A'.card : ℝ) := hA'card
      have hA'low_q : c₀ * (q : ℝ) ^ (3 * δ / 4) ≤ (A'.card : ℝ) := by
        have h1 : (3 : ℝ) / 4 ≤ 1 - C₀ * ε := by linarith
        have hexp : 3 * δ / 4 ≤ δ * (1 - C₀ * ε) := by
          have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hδ)
          linarith
        have hq_exp : (q : ℝ) ^ (3 * δ / 4) ≤ (A.card : ℝ) ^ (1 - C₀ * ε) := by
          calc (q : ℝ) ^ (3 * δ / 4) ≤ (q : ℝ) ^ (δ * (1 - C₀ * ε)) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
            _ = ((q : ℝ) ^ δ) ^ (1 - C₀ * ε) := by rw [Real.rpow_mul (by positivity)]
            _ ≤ (A.card : ℝ) ^ (1 - C₀ * ε) :=
                Real.rpow_le_rpow (by positivity) (le_of_lt hlow) (by linarith [hC₀ε])
        exact le_trans (mul_le_mul_of_nonneg_left hq_exp (le_of_lt hc₀)) hA'low_A
      have hB1 : (q : ℝ) ^ (δ / 2) ≤ (A'.card : ℝ) := by
        have hq_ge : (max 1 (1 / c₀)) ^ (4 / δ) ≤ (q : ℝ) := by
          have h1 : (max 1 (1 / c₀)) ^ (4 / δ) ≤
              max ((max 1 (1 / c₀)) ^ (4 / δ)) ((max 1 M) ^ (2 / δ)) := le_max_left _ _
          have h2 : max ((max 1 (1 / c₀)) ^ (4 / δ)) ((max 1 M) ^ (2 / δ)) ≤
              max ((max 1 (2 / c₀)) ^ (12 / (5 * δ)))
                (max ((max 1 (1 / c₀)) ^ (4 / δ)) ((max 1 M) ^ (2 / δ))) := le_max_right _ _
          have h3 : max ((max 1 (2 / c₀)) ^ (12 / (5 * δ)))
                (max ((max 1 (1 / c₀)) ^ (4 / δ)) ((max 1 M) ^ (2 / δ))) ≤ Q₀ := le_max_right _ _
          exact le_trans h1 (le_trans h2 (le_trans h3 (le_of_lt hQ₀_lt_q)))
        have h1 : 1 / c₀ ≤ (q : ℝ) ^ (δ / 4) := by
          have hpow := Real.rpow_le_rpow (by positivity) hq_ge (by positivity : 0 ≤ δ / 4)
          rw [← Real.rpow_mul (by positivity)] at hpow
          have hcancel : (4 / δ) * (δ / 4) = 1 := by field_simp
          rw [hcancel, Real.rpow_one] at hpow
          exact le_trans (le_max_right 1 (1 / c₀)) hpow
        have h2 : (q : ℝ) ^ (δ / 2) ≤ c₀ * (q : ℝ) ^ (3 * δ / 4) := by
          have h34 : (q : ℝ) ^ (3 * δ / 4) = (q : ℝ) ^ (δ / 4) * (q : ℝ) ^ (δ / 2) := by
            rw [← Real.rpow_add (by linarith)]
            congr 1; ring
          rw [h34]
          calc (q : ℝ) ^ (δ / 2) = c₀ * (1 / c₀) * (q : ℝ) ^ (δ / 2) := by field_simp
            _ ≤ c₀ * (q : ℝ) ^ (δ / 4) * (q : ℝ) ^ (δ / 2) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact mul_le_mul_of_nonneg_left h1 (le_of_lt hc₀)
            _ = c₀ * ((q : ℝ) ^ (δ / 4) * (q : ℝ) ^ (δ / 2)) := by ring
        exact le_trans h2 hA'low_q
      have hB2 : (q : ℝ) ^ (δ / 3) ≤ (A'.card : ℝ) / 2 := by
        have hq_ge : (max 1 (2 / c₀)) ^ (12 / (5 * δ)) ≤ (q : ℝ) := by
          have := le_max_left ((max 1 (2 / c₀)) ^ (12 / (5 * δ)))
            (max ((max 1 (1 / c₀)) ^ (4 / δ)) ((max 1 M) ^ (2 / δ)))
          exact le_trans this (le_trans (le_max_right _ _) (le_of_lt hQ₀_lt_q))
        have h1 : 2 / c₀ ≤ (q : ℝ) ^ (5 * δ / 12) := by
          have hpow := Real.rpow_le_rpow (by positivity) hq_ge (by positivity : 0 ≤ 5 * δ / 12)
          rw [← Real.rpow_mul (by positivity)] at hpow
          have hcancel : (12 / (5 * δ)) * (5 * δ / 12) = 1 := by field_simp
          rw [hcancel, Real.rpow_one] at hpow
          exact le_trans (le_max_right 1 (2 / c₀)) hpow
        have h2 : 2 * (q : ℝ) ^ (δ / 3) ≤ c₀ * (q : ℝ) ^ (3 * δ / 4) := by
          have h34 : (q : ℝ) ^ (3 * δ / 4) = (q : ℝ) ^ (5 * δ / 12) * (q : ℝ) ^ (δ / 3) := by
            rw [← Real.rpow_add (by linarith)]
            congr 1; ring
          rw [h34]
          calc 2 * (q : ℝ) ^ (δ / 3) = c₀ * (2 / c₀) * (q : ℝ) ^ (δ / 3) := by field_simp
            _ ≤ c₀ * (q : ℝ) ^ (5 * δ / 12) * (q : ℝ) ^ (δ / 3) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact mul_le_mul_of_nonneg_left h1 (le_of_lt hc₀)
            _ = c₀ * ((q : ℝ) ^ (5 * δ / 12) * (q : ℝ) ^ (δ / 3)) := by ring
        linarith
      have hA'_gt1 : (1 : ℝ) < (A'.card : ℝ) := by
        have h1 : (1 : ℝ) < (q : ℝ) ^ (δ / 2) := Real.one_lt_rpow (by linarith) (by positivity)
        linarith
      have hA'_card2 : 2 ≤ A'.card := by
        have : 1 < A'.card := by exact_mod_cast hA'_gt1
        omega
      have hex_nz : ∃ a₀ ∈ A', a₀ ≠ 0 := by
        have hne : (A'.erase 0).Nonempty := by
          rw [← Finset.card_pos]
          have := Finset.card_erase_le (s := A') (a := (0 : ZMod q))
          have hsub : A'.card - 1 ≤ (A'.erase 0).card := Finset.pred_card_le_card_erase
          omega
        rcases hne with ⟨a₀, ha₀⟩
        exact ⟨a₀, (Finset.mem_erase.mp ha₀).2, (Finset.mem_erase.mp ha₀).1⟩
      rcases hex_nz with ⟨a₀, ha₀, ha₀_nz⟩
      set A₀ : Finset (ZMod q) := A'.image (a₀⁻¹ * ·)
      have hA₀_card : A₀.card = A'.card :=
        Finset.card_image_of_injective A' (mul_right_injective₀ (inv_ne_zero ha₀_nz))
      have h1_mem : (1 : ZMod q) ∈ A₀ :=
        Finset.mem_image.mpr ⟨a₀, ha₀, inv_mul_cancel₀ ha₀_nz⟩
      have hA₀_diff_sub :
          Specs.MainStatement.sumset (Specs.MainStatement.prodset A₀ A₀)
            ((Specs.MainStatement.prodset A₀ A₀).image (-·)) ⊆
          (Specs.MainStatement.sumset (Specs.MainStatement.prodset A' A')
            ((Specs.MainStatement.prodset A' A').image (-·))).image ((a₀⁻¹ * a₀⁻¹) * ·) := by
        intro z hz
        simp only [Specs.MainStatement.sumset, Specs.MainStatement.prodset, Finset.mem_image,
          Finset.mem_product] at hz ⊢
        rcases hz with ⟨⟨u, v⟩, ⟨⟨⟨x', y'⟩, ⟨hx', hy'⟩, rfl⟩,
          ⟨w, ⟨⟨z', w'⟩, ⟨hz', hw'⟩, rfl⟩, rfl⟩⟩, rfl⟩
        rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp hy' with ⟨y, hy, rfl⟩
        rcases Finset.mem_image.mp hz' with ⟨z₀, hz₀, rfl⟩
        rcases Finset.mem_image.mp hw' with ⟨w₀, hw₀, rfl⟩
        refine ⟨x * y + -(z₀ * w₀), ?_, by ring⟩
        exact ⟨(x * y, -(z₀ * w₀)),
          ⟨⟨(x, y), ⟨hx, hy⟩, rfl⟩, ⟨z₀ * w₀, ⟨(z₀, w₀), ⟨hz₀, hw₀⟩, rfl⟩, rfl⟩⟩, rfl⟩
      set K₁ : ℝ := max 1 C'₀ * K ^ C₀
      have hK₁_ge1 : 1 ≤ K₁ :=
        one_le_mul_of_one_le_of_one_le (le_max_left 1 C'₀) (Real.one_le_rpow hK_ge1 (le_of_lt hC₀))
      have hA₀_diff_bound :
          ((Specs.MainStatement.sumset (Specs.MainStatement.prodset A₀ A₀)
            ((Specs.MainStatement.prodset A₀ A₀).image (-·))).card : ℝ) ≤ K₁ * (A₀.card : ℝ) := by
        have hle1 : (Specs.MainStatement.sumset (Specs.MainStatement.prodset A₀ A₀)
            ((Specs.MainStatement.prodset A₀ A₀).image (-·))).card ≤
            (Specs.MainStatement.sumset (Specs.MainStatement.prodset A' A')
              ((Specs.MainStatement.prodset A' A').image (-·))).card :=
          le_trans (Finset.card_le_card hA₀_diff_sub) Finset.card_image_le
        have hle2 : ((Specs.MainStatement.sumset (Specs.MainStatement.prodset A' A')
            ((Specs.MainStatement.prodset A' A').image (-·))).card : ℝ) ≤
            C'₀ * K ^ C₀ * (A'.card : ℝ) := hA'diff
        calc ((Specs.MainStatement.sumset (Specs.MainStatement.prodset A₀ A₀)
              ((Specs.MainStatement.prodset A₀ A₀).image (-·))).card : ℝ)
            ≤ ((Specs.MainStatement.sumset (Specs.MainStatement.prodset A' A')
              ((Specs.MainStatement.prodset A' A').image (-·))).card : ℝ) := Nat.cast_le.mpr hle1
          _ ≤ C'₀ * K ^ C₀ * (A'.card : ℝ) := hle2
          _ ≤ max 1 C'₀ * K ^ C₀ * (A'.card : ℝ) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact mul_le_mul_of_nonneg_right (le_max_right 1 C'₀) (by positivity)
          _ = K₁ * (A₀.card : ℝ) := by rw [hA₀_card]
      have hPoly_upper := hPoly (ZMod q) A₀ K₁ hK₁_ge1 h1_mem hA₀_diff_bound
      have hA₀_le_A : (A₀.card : ℝ) ≤ (A.card : ℝ) := by
        rw [hA₀_card]
        exact Nat.cast_le.mpr (Finset.card_le_card hA'sub)
      have hK₁_pow : K₁ ^ C_p ≤ (max 1 C'₀) ^ C_p * (A.card : ℝ) ^ (E * ε) := by
        have hA_nn : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
        have hC'₀_nn : (0 : ℝ) ≤ max 1 C'₀ := le_trans zero_le_one (le_max_left 1 C'₀)
        have hK_nn : 0 ≤ K := le_trans zero_le_one hK_ge1
        calc K₁ ^ C_p = (max 1 C'₀) ^ C_p * (K ^ C₀) ^ C_p := by
              rw [Real.mul_rpow hC'₀_nn (Real.rpow_nonneg hK_nn C₀)]
          _ ≤ (max 1 C'₀) ^ C_p * (((A.card : ℝ) ^ ε) ^ C₀) ^ C_p := by
              apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hC'₀_nn C_p)
              apply Real.rpow_le_rpow (Real.rpow_nonneg hK_nn C₀) _ (le_of_lt hCp)
              exact Real.rpow_le_rpow hK_nn hK_le_Aε (le_of_lt hC₀)
          _ = (max 1 C'₀) ^ C_p * (A.card : ℝ) ^ (E * ε) := by
              congr 1
              rw [← Real.rpow_mul hA_nn, ← Real.rpow_mul hA_nn]
              congr 1
              dsimp only [E]
              ring
      have hUpper_q :
          ((Specs.CombinatoricsHelpers.evalPolySet (ZMod q) A₀ P_pair.2).card : ℝ) ≤
            M * (q : ℝ) ^ (1 - δ / 2) := by
        have hA₀_nn : (0 : ℝ) ≤ (A₀.card : ℝ) := Nat.cast_nonneg _
        have hA_nn : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
        have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg _
        have hC'₀_nn : (0 : ℝ) ≤ max 1 C'₀ := le_trans zero_le_one (le_max_left 1 C'₀)
        have hEε_nn : 0 ≤ E * ε := mul_nonneg (le_of_lt hE) (le_of_lt hε)
        have h1Eε_nn : 0 ≤ 1 + E * ε := add_nonneg zero_le_one hEε_nn
        have hrhs1_nn : 0 ≤ C_p * ((max 1 C'₀) ^ C_p * (A.card : ℝ) ^ (E * ε)) :=
          mul_nonneg (le_of_lt hCp) (mul_nonneg (Real.rpow_nonneg hC'₀_nn C_p) (Real.rpow_nonneg hA_nn _))
        calc ((Specs.CombinatoricsHelpers.evalPolySet (ZMod q) A₀ P_pair.2).card : ℝ)
            ≤ C_p * K₁ ^ C_p * (A₀.card : ℝ) := hPoly_upper
          _ ≤ C_p * ((max 1 C'₀) ^ C_p * (A.card : ℝ) ^ (E * ε)) * (A.card : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hK₁_pow (le_of_lt hCp)) hA₀_le_A hA₀_nn hrhs1_nn
          _ = M * (A.card : ℝ) ^ (1 + E * ε) := by
              rw [Real.rpow_add hA_pos, Real.rpow_one]
              dsimp only [M]
              ring
          _ ≤ M * ((q : ℝ) ^ (1 - δ)) ^ (1 + E * ε) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow hA_nn (le_of_lt hhigh) h1Eε_nn) (le_of_lt hM)
          _ = M * (q : ℝ) ^ ((1 - δ) * (1 + E * ε)) := by
              rw [← Real.rpow_mul hq_nn]
          _ ≤ M * (q : ℝ) ^ (1 - δ / 2) := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt hM)
              apply Real.rpow_le_rpow_of_exponent_le hq_ge1
              have h1 : (1 - δ) * (1 + E * ε) = 1 - δ + (1 - δ) * (E * ε) := by ring
              have h2 : (1 - δ) * (E * ε) ≤ 1 * (δ / 2) :=
                mul_le_mul (sub_le_self 1 (le_of_lt hδ)) hEε hEε_nn zero_le_one
              calc (1 - δ) * (1 + E * ε) = 1 - δ + (1 - δ) * (E * ε) := h1
                _ ≤ 1 - δ + 1 * (δ / 2) := add_le_add_left h2 (1 - δ)
                _ = 1 - δ / 2 := by ring
      have hA₀_B1 : (q : ℝ) ^ (δ / 2) ≤ (A₀.card : ℝ) := by rw [hA₀_card]; exact hB1
      have hA₀_B2 : (q : ℝ) ^ (δ / 3) ≤ (A₀.card : ℝ) / 2 := by rw [hA₀_card]; exact hB2
      have hSurj_init : HasLinearSurjection A₀ k := lemma_4_1 A₀ δ hδ hq55 hA₀_B1 hA₀_B2
      have hSurj_var0 :
          HasLinearSurjection
            (Specs.CombinatoricsHelpers.evalPolySet (ZMod q) A₀
              (.var 0 : Specs.CombinatoricsHelpers.PolyExpr 1)) ((k - 1) + 1) := by
        rw [evalPolySet_var0, Nat.sub_add_cancel hk_pos]
        exact hSurj_init
      have hSurj_final := reduce_rank_iter A₀ (k - 1) 1 (.var 0) hSurj_var0
      have hLower_q : (q : ℝ) ≤ ((Specs.CombinatoricsHelpers.evalPolySet (ZMod q) A₀ P_pair.2).card : ℝ) :=
        Nat.cast_le.mpr (card_ge_of_hasLinearSurjection_one _ hSurj_final)
      have hq_le_M : (q : ℝ) ^ (δ / 2) ≤ M := by
        have hcomb : (q : ℝ) ^ (δ / 2) * (q : ℝ) ^ (1 - δ / 2) ≤ M * (q : ℝ) ^ (1 - δ / 2) := by
          rw [← Real.rpow_add hq_pos]
          have : δ / 2 + (1 - δ / 2) = 1 := by ring
          rw [this, Real.rpow_one]
          exact le_trans hLower_q hUpper_q
        exact le_of_mul_le_mul_right hcomb (Real.rpow_pos_of_pos hq_pos _)
      have hq_gt_M : M < (q : ℝ) ^ (δ / 2) := by
        have hq_gt : (max 1 M) ^ (2 / δ) < (q : ℝ) := by
          have h1 : (max 1 M) ^ (2 / δ) ≤
              max ((max 1 (1 / c₀)) ^ (4 / δ)) ((max 1 M) ^ (2 / δ)) := le_max_right _ _
          have h2 : max ((max 1 (1 / c₀)) ^ (4 / δ)) ((max 1 M) ^ (2 / δ)) ≤
              max ((max 1 (2 / c₀)) ^ (12 / (5 * δ)))
                (max ((max 1 (1 / c₀)) ^ (4 / δ)) ((max 1 M) ^ (2 / δ))) := le_max_right _ _
          have h3 : max ((max 1 (2 / c₀)) ^ (12 / (5 * δ)))
                (max ((max 1 (1 / c₀)) ^ (4 / δ)) ((max 1 M) ^ (2 / δ))) ≤ Q₀ := le_max_right _ _
          exact lt_of_le_of_lt (le_trans h1 (le_trans h2 h3)) hQ₀_lt_q
        have h1M_nn : (0 : ℝ) ≤ max 1 M := le_trans zero_le_one (le_max_left 1 M)
        have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg h1M_nn _) hq_gt (half_pos hδ)
        rw [← Real.rpow_mul h1M_nn] at hpow
        have hcancel : (2 / δ) * (δ / 2) = 1 := by field_simp
        rw [hcancel, Real.rpow_one] at hpow
        exact lt_of_le_of_lt (le_max_right 1 M) hpow
      exact not_le_of_gt hq_gt_M hq_le_M

end Impl.SumProduct.Theorem1_1
