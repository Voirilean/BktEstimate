import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import BktEstimate.Impl.Incidence.GridPopularSlice

/-!
# Popular abscissa and large translated fiber graph

We double count collinear triples `(t, x₀, x₁) ∈ B × A × A_add`.
For each `x₁ ∈ A_add` the fiber has size at least `θ`; deleting the diagonal
`x₀ = x₁` loses at most `|B|` pairs.  Since `4 |B| |A| ≤ |A_add| θ` and (as the
fibers are nonempty) `A_add ⊆ A`, we get `4 |B| ≤ θ`, so at least `(3/4) θ`
pairs survive for each `x₁`.  Averaging over `x₀ ∈ A` gives the result.
-/

namespace Impl.Incidence.PopularAbscissa

open Finset
open scoped BigOperators

/-- Collinear triples `(t, x₀, x₁)` with `x₀ ∈ A`, `x₁ ∈ A_add` and `x₀ ≠ x₁`. -/
private def triplesR {q : ℕ} (A A_add B : Finset (ZMod q)) :
    Finset (ZMod q × (ZMod q × ZMod q)) :=
  (B ×ˢ (A ×ˢ A_add)).filter fun p =>
    p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ (1 - p.1) * p.2.1 + p.1 * p.2.2 ∈ A ∧ p.2.1 ≠ p.2.2

/-- Pairs `(t, x₁) ∈ B × A_add` counted for a fixed abscissa `x₀`. -/
private def sliceS {q : ℕ} (A A_add B : Finset (ZMod q)) (x0 : ZMod q) :
    Finset (ZMod q × ZMod q) :=
  (B ×ˢ A_add).filter fun p =>
    p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ (1 - p.1) * x0 + p.1 * p.2 ∈ A ∧ p.2 ≠ x0

/-- Pairs `(t, x₀) ∈ B × A` with `x₀ ≠ x₁`, for a fixed `x₁ ∈ A_add`. -/
private def sliceG {q : ℕ} (A _A_add B : Finset (ZMod q)) (x1 : ZMod q) :
    Finset (ZMod q × ZMod q) :=
  (B ×ˢ A).filter fun p =>
    p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ (1 - p.1) * p.2 + p.1 * x1 ∈ A ∧ p.2 ≠ x1

private lemma card_slice_S {q : ℕ} (A A_add B : Finset (ZMod q))
    (x0 : ZMod q) (hx0 : x0 ∈ A) :
    ((triplesR A A_add B).filter fun p => p.2.1 = x0).card =
      (sliceS A A_add B x0).card := by
  classical
  let emb : ZMod q × ZMod q → ZMod q × (ZMod q × ZMod q) :=
    fun p => (p.1, (x0, p.2))
  have hinj : Function.Injective emb := by
    intro a b h
    simp only [emb, Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.2
  have himage : (sliceS A A_add B x0).image emb =
      (triplesR A A_add B).filter fun p => p.2.1 = x0 := by
    ext p
    rcases p with ⟨b, x0', x1⟩
    simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨r, hr, heq⟩
      dsimp [emb] at heq
      rcases r with ⟨b', x1'⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨hb', hx0eq, hx1'⟩
      subst b'
      subst x0'
      subst x1'
      constructor
      · simp [triplesR, sliceS, hx0] at hr ⊢
        tauto
      · rfl
    · rintro ⟨hr, hx0eq⟩
      subst x0'
      refine ⟨(b, x1), ?_, ?_⟩
      · simp [triplesR, sliceS] at hr ⊢
        tauto
      · simp [emb]
  rw [← himage, card_image_of_injective _ hinj]

private lemma card_slice_G {q : ℕ} (A A_add B : Finset (ZMod q))
    (x1 : ZMod q) (hx1 : x1 ∈ A_add) :
    ((triplesR A A_add B).filter fun p => p.2.2 = x1).card =
      (sliceG A A_add B x1).card := by
  classical
  let emb : ZMod q × ZMod q → ZMod q × (ZMod q × ZMod q) :=
    fun p => (p.1, (p.2, x1))
  have hinj : Function.Injective emb := by
    intro a b h
    simp only [emb, Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.1
  have himage : (sliceG A A_add B x1).image emb =
      (triplesR A A_add B).filter fun p => p.2.2 = x1 := by
    ext p
    rcases p with ⟨b, x0', x1'⟩
    simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨r, hr, heq⟩
      dsimp [emb] at heq
      rcases r with ⟨b', x0''⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨hb', hx0'', hx1eq⟩
      subst b'
      subst x0''
      subst x1'
      constructor
      · simp [triplesR, sliceG, hx1] at hr ⊢
        tauto
      · rfl
    · rintro ⟨hr, hx1eq⟩
      subst x1'
      refine ⟨(b, x0'), ?_, ?_⟩
      · simp [triplesR, sliceG] at hr ⊢
        tauto
      · simp [emb]
  rw [← himage, card_image_of_injective _ hinj]

private lemma sum_card_S_eq_card_R {q : ℕ} (A A_add B : Finset (ZMod q)) :
    (∑ x0 ∈ A, (sliceS A A_add B x0).card) = (triplesR A A_add B).card := by
  classical
  let T := triplesR A A_add B
  have hdisj : (A : Set (ZMod q)).PairwiseDisjoint fun x0 => T.filter fun p => p.2.1 = x0 := by
    intro x _ y _ hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp
    rw [mem_filter] at hp ⊢
    intro hy
    exact hxy (hp.2.symm.trans hy.2)
  have hunion : T.filter (fun p => p.2.1 ∈ A) =
      A.biUnion fun x0 => T.filter fun p => p.2.1 = x0 := by
    ext p
    simp only [mem_filter, mem_biUnion]
    constructor
    · intro ⟨hp, hx⟩
      exact ⟨p.2.1, hx, hp, rfl⟩
    · rintro ⟨x0, hx0, hp, hxeq⟩
      exact ⟨hp, by simpa [hxeq] using hx0⟩
  have hT : T.filter (fun p => p.2.1 ∈ A) = T := by
    ext p
    simp only [mem_filter, and_iff_left_iff_imp]
    intro hp
    simp [T, triplesR] at hp
    tauto
  calc
    (∑ x0 ∈ A, (sliceS A A_add B x0).card) =
        ∑ x0 ∈ A, (T.filter fun p => p.2.1 = x0).card := by
          refine sum_congr rfl ?_
          intro x0 hx0
          exact (card_slice_S A A_add B x0 hx0).symm
    _ = (A.biUnion fun x0 => T.filter fun p => p.2.1 = x0).card := (card_biUnion hdisj).symm
    _ = (T.filter fun p => p.2.1 ∈ A).card := by rw [hunion]
    _ = T.card := by rw [hT]

private lemma sum_card_G_eq_card_R {q : ℕ} (A A_add B : Finset (ZMod q)) :
    (∑ x1 ∈ A_add, (sliceG A A_add B x1).card) = (triplesR A A_add B).card := by
  classical
  let T := triplesR A A_add B
  have hdisj : (A_add : Set (ZMod q)).PairwiseDisjoint fun x1 => T.filter fun p => p.2.2 = x1 := by
    intro x _ y _ hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp
    rw [mem_filter] at hp ⊢
    intro hy
    exact hxy (hp.2.symm.trans hy.2)
  have hunion : T.filter (fun p => p.2.2 ∈ A_add) =
      A_add.biUnion fun x1 => T.filter fun p => p.2.2 = x1 := by
    ext p
    simp only [mem_filter, mem_biUnion]
    constructor
    · intro ⟨hp, hx⟩
      exact ⟨p.2.2, hx, hp, rfl⟩
    · rintro ⟨x1, hx1, hp, hxeq⟩
      exact ⟨hp, by simpa [hxeq] using hx1⟩
  have hT : T.filter (fun p => p.2.2 ∈ A_add) = T := by
    ext p
    simp only [mem_filter, and_iff_left_iff_imp]
    intro hp
    simp [T, triplesR] at hp
    tauto
  calc
    (∑ x1 ∈ A_add, (sliceG A A_add B x1).card) =
        ∑ x1 ∈ A_add, (T.filter fun p => p.2.2 = x1).card := by
          refine sum_congr rfl ?_
          intro x1 hx1
          exact (card_slice_G A A_add B x1 hx1).symm
    _ = (A_add.biUnion fun x1 => T.filter fun p => p.2.2 = x1).card := (card_biUnion hdisj).symm
    _ = (T.filter fun p => p.2.2 ∈ A_add).card := by rw [hunion]
    _ = T.card := by rw [hT]

private lemma fiber_le_sliceG_add_B {q : ℕ} (A A_add B : Finset (ZMod q)) (x1 : ZMod q) :
    (GridPopularSlice.fiber A B x1).card ≤ (sliceG A A_add B x1).card + B.card := by
  classical
  let emb : ZMod q → ZMod q × ZMod q := fun b => (b, x1)
  have hsub : GridPopularSlice.fiber A B x1 ⊆ sliceG A A_add B x1 ∪ B.image emb := by
    intro p hp
    rcases p with ⟨b, x0⟩
    have hp' := GridPopularSlice.mem_fiber.mp hp
    rw [mem_union]
    by_cases hne : x0 ≠ x1
    · left
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hp'.1, hp'.2.1⟩,
        ⟨hp'.2.2.2.1, hp'.2.2.2.2.1, hp'.2.2.2.2.2, hne⟩⟩
    · right
      have hx : x0 = x1 := not_not.mp hne
      subst x0
      exact mem_image.mpr ⟨b, hp'.1, rfl⟩
  calc
    (GridPopularSlice.fiber A B x1).card ≤ (sliceG A A_add B x1 ∪ B.image emb).card :=
      card_le_card hsub
    _ ≤ (sliceG A A_add B x1).card + (B.image emb).card := card_union_le _ _
    _ ≤ (sliceG A A_add B x1).card + B.card :=
      Nat.add_le_add_left (card_image_le : (B.image emb).card ≤ B.card) _

theorem popular_abscissa :
    ∀ {q : ℕ} (A A_add B : Finset (ZMod q)) (θ : ℝ),
      A.Nonempty → 0 < θ →
      (∀ x1 ∈ A_add, θ ≤ ((GridPopularSlice.fiber A B x1).card : ℝ)) →
      4 * (B.card : ℝ) * (A.card : ℝ) ≤ (A_add.card : ℝ) * θ →
      ∃ x0 ∈ A,
        (3 / 4 : ℝ) * (A_add.card : ℝ) * θ / (A.card : ℝ) ≤
          ((sliceS A A_add B x0).card : ℝ) := by
  intro q A A_add B θ hAne hθpos hfiber hinc
  classical
  have hAcard_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast card_pos.mpr hAne
  have hAadd_subset : A_add ⊆ A := by
    intro x1 hx1
    have hle := hfiber x1 hx1
    have hposR : (0 : ℝ) < ((GridPopularSlice.fiber A B x1).card : ℝ) :=
      lt_of_lt_of_le hθpos hle
    have hposN : 0 < (GridPopularSlice.fiber A B x1).card := by exact_mod_cast hposR
    obtain ⟨p, hp⟩ := card_pos.mp hposN
    exact (GridPopularSlice.mem_fiber.mp hp).2.2.1
  have hAadd_le_A : (A_add.card : ℝ) ≤ (A.card : ℝ) := by
    exact_mod_cast card_le_card hAadd_subset
  have hthetaB : 4 * (B.card : ℝ) ≤ θ := by
    have h1 : 4 * (B.card : ℝ) * (A.card : ℝ) ≤ (A.card : ℝ) * θ := by
      calc
        4 * (B.card : ℝ) * (A.card : ℝ) ≤ (A_add.card : ℝ) * θ := hinc
        _ ≤ (A.card : ℝ) * θ := mul_le_mul_of_nonneg_right hAadd_le_A (le_of_lt hθpos)
    nlinarith
  have hsumFiber_lower :
      (A_add.card : ℝ) * θ ≤ ∑ x1 ∈ A_add, ((GridPopularSlice.fiber A B x1).card : ℝ) := by
    calc
      (A_add.card : ℝ) * θ = ∑ x1 ∈ A_add, θ := by simp [nsmul_eq_mul]
      _ ≤ ∑ x1 ∈ A_add, ((GridPopularSlice.fiber A B x1).card : ℝ) := by
        refine sum_le_sum ?_
        intro x1 hx1
        exact hfiber x1 hx1
  have hsumFiber_upper :
      (∑ x1 ∈ A_add, ((GridPopularSlice.fiber A B x1).card : ℝ)) ≤
        (∑ x1 ∈ A_add, ((sliceG A A_add B x1).card : ℝ)) +
          (A_add.card : ℝ) * (B.card : ℝ) := by
    calc
      (∑ x1 ∈ A_add, ((GridPopularSlice.fiber A B x1).card : ℝ)) ≤
          ∑ x1 ∈ A_add, (((sliceG A A_add B x1).card + B.card : ℕ) : ℝ) := by
            refine sum_le_sum ?_
            intro x1 hx1
            exact_mod_cast fiber_le_sliceG_add_B A A_add B x1
      _ = (∑ x1 ∈ A_add, ((sliceG A A_add B x1).card : ℝ)) +
            ∑ x1 ∈ A_add, (B.card : ℝ) := by simp [Nat.cast_add, sum_add_distrib]
      _ = (∑ x1 ∈ A_add, ((sliceG A A_add B x1).card : ℝ)) +
            (A_add.card : ℝ) * (B.card : ℝ) := by simp [nsmul_eq_mul]
  have hsumG_lower :
      (3 / 4 : ℝ) * (A_add.card : ℝ) * θ ≤
        ∑ x1 ∈ A_add, ((sliceG A A_add B x1).card : ℝ) := by
    have hsub : (A_add.card : ℝ) * θ - (A_add.card : ℝ) * (B.card : ℝ) ≤
        ∑ x1 ∈ A_add, ((sliceG A A_add B x1).card : ℝ) := by
      linarith [hsumFiber_lower, hsumFiber_upper]
    have hB : (B.card : ℝ) ≤ θ / 4 := by nlinarith
    have hθsub : (3 / 4 : ℝ) * θ ≤ θ - (B.card : ℝ) := by nlinarith
    have hcoef : (3 / 4 : ℝ) * (A_add.card : ℝ) * θ ≤
        (A_add.card : ℝ) * θ - (A_add.card : ℝ) * (B.card : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hθsub (by positivity : (0 : ℝ) ≤ (A_add.card : ℝ))
      nlinarith
    exact le_trans hcoef hsub
  have hsumS_real : (∑ x0 ∈ A, ((sliceS A A_add B x0).card : ℝ)) =
      ((triplesR A A_add B).card : ℝ) := by
    exact_mod_cast sum_card_S_eq_card_R A A_add B
  have hsumG_real : (∑ x1 ∈ A_add, ((sliceG A A_add B x1).card : ℝ)) =
      ((triplesR A A_add B).card : ℝ) := by
    exact_mod_cast sum_card_G_eq_card_R A A_add B
  have hsumS_lower :
      (3 / 4 : ℝ) * (A_add.card : ℝ) * θ ≤
        ∑ x0 ∈ A, ((sliceS A A_add B x0).card : ℝ) := by
    rw [hsumS_real, ← hsumG_real]
    exact hsumG_lower
  let target : ℝ := (3 / 4 : ℝ) * (A_add.card : ℝ) * θ / (A.card : ℝ)
  by_contra hno
  push_neg at hno
  have hsum_lt : (∑ x0 ∈ A, ((sliceS A A_add B x0).card : ℝ)) <
      ∑ x0 ∈ A, target := by
    refine Finset.sum_lt_sum ?_ ?_
    · intro x0 hx0
      exact le_of_lt (hno x0 hx0)
    · obtain ⟨x0, hx0⟩ := hAne
      exact ⟨x0, hx0, hno x0 hx0⟩
  have hsum_target : (∑ x0 ∈ A, target) = (3 / 4 : ℝ) * (A_add.card : ℝ) * θ := by
    simp only [sum_const, nsmul_eq_mul]
    dsimp [target]
    field_simp [ne_of_gt hAcard_pos]
    ring
  rw [hsum_target] at hsum_lt
  linarith

end Impl.Incidence.PopularAbscissa
