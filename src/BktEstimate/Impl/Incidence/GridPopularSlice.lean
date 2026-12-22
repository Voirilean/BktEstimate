import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Uniform popular fibers of collinear triples

`collinearTriples A B` is the set of tuples `(t, x₀, x₁) ∈ B × A × A` with
`t ≠ 0`, `t ≠ 1`, and `(1 - t) * x₀ + t * x₁ ∈ A`, as in card C06A.
`fiber A B x₁` is the corresponding set of pairs `(t, x₀)`.
-/

namespace Impl.Incidence.GridPopularSlice

open Finset
open scoped BigOperators

/-- Collinear triples `(t, x₀, x₁)` appearing in the grid sum-product argument. -/
def collinearTriples {q : ℕ} (A B : Finset (ZMod q)) :
    Finset (ZMod q × ZMod q × ZMod q) :=
  (B ×ˢ (A ×ˢ A)).filter fun p =>
    p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ (1 - p.1) * p.2.1 + p.1 * p.2.2 ∈ A

/-- Pairs `(t, x₀)` for which `(t, x₀, x₁)` is a collinear triple. -/
def fiber {q : ℕ} (A B : Finset (ZMod q)) (x1 : ZMod q) :
    Finset (ZMod q × ZMod q) :=
  (B ×ˢ A).filter fun p =>
    p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ (1 - p.1) * p.2 + p.1 * x1 ∈ A ∧ x1 ∈ A

lemma mem_collinearTriples {q : ℕ} {A B : Finset (ZMod q)} {t x0 x1 : ZMod q} :
    (t, x0, x1) ∈ collinearTriples A B ↔
      t ∈ B ∧ x0 ∈ A ∧ x1 ∈ A ∧ t ≠ 0 ∧ t ≠ 1 ∧ (1 - t) * x0 + t * x1 ∈ A := by
  classical
  simp only [collinearTriples, mem_filter, mem_product]
  constructor <;> intro h <;> tauto

lemma mem_fiber {q : ℕ} {A B : Finset (ZMod q)} {t x0 x1 : ZMod q} :
    (t, x0) ∈ fiber A B x1 ↔
      t ∈ B ∧ x0 ∈ A ∧ x1 ∈ A ∧ t ≠ 0 ∧ t ≠ 1 ∧ (1 - t) * x0 + t * x1 ∈ A := by
  classical
  simp only [fiber, mem_filter, mem_product]
  constructor <;> intro h <;> tauto

lemma mem_fiber_iff_mem_triples {q : ℕ} {A B : Finset (ZMod q)} {t x0 x1 : ZMod q} :
    (t, x0) ∈ fiber A B x1 ↔ (t, x0, x1) ∈ collinearTriples A B := by
  rw [mem_fiber, mem_collinearTriples]

lemma triple_third_mem {q : ℕ} {A B : Finset (ZMod q)}
    {p : ZMod q × ZMod q × ZMod q} (hp : p ∈ collinearTriples A B) : p.2.2 ∈ A := by
  classical
  rcases p with ⟨t, x0, x1⟩
  rw [mem_collinearTriples] at hp
  exact hp.2.2.1

lemma fiber_card_eq_filter {q : ℕ} (A B : Finset (ZMod q)) (x1 : ZMod q) :
    (fiber A B x1).card =
      ((collinearTriples A B).filter fun p => p.2.2 = x1).card := by
  classical
  let emb : ZMod q × ZMod q → ZMod q × ZMod q × ZMod q := fun p => (p.1, p.2, x1)
  have hinj : Function.Injective emb := by
    intro a b h
    simp only [emb, Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.1
  have himage :
      (fiber A B x1).image emb =
        (collinearTriples A B).filter fun p => p.2.2 = x1 := by
    ext p
    simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨(mem_fiber_iff_mem_triples).1 hr, rfl⟩
    · intro hp
      rcases p with ⟨t, x0, x1'⟩
      rcases hp with ⟨hpT, hx⟩
      subst hx
      exact ⟨(t, x0), (mem_fiber_iff_mem_triples).2 hpT, rfl⟩
  rw [← himage]
  exact (card_image_of_injective _ hinj).symm

lemma slice_card_eq_sum {q : ℕ} (A B : Finset (ZMod q))
    {A' : Finset (ZMod q)} (_hA' : A' ⊆ A) :
    ((collinearTriples A B).filter fun p => p.2.2 ∈ A').card =
      ∑ x1 ∈ A', (fiber A B x1).card := by
  classical
  let T := collinearTriples A B
  have hdisj :
      (A' : Set (ZMod q)).PairwiseDisjoint fun x1 => T.filter fun p => p.2.2 = x1 := by
    intro x _ y _ hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp
    rw [mem_filter] at hp ⊢
    intro hy
    exact hxy (hp.2.symm.trans hy.2)
  have hunion :
      T.filter (fun p => p.2.2 ∈ A') =
        A'.biUnion fun x1 => T.filter fun p => p.2.2 = x1 := by
    ext p
    simp only [mem_filter, mem_biUnion]
    constructor
    · intro ⟨hp, hx⟩
      exact ⟨p.2.2, hx, hp, rfl⟩
    · intro ⟨x1, hx1, hp, hxeq⟩
      exact ⟨hp, hxeq.symm ▸ hx1⟩
  rw [hunion, card_biUnion hdisj]
  refine sum_congr rfl ?_
  intro x1 _
  exact (fiber_card_eq_filter A B x1).symm

theorem triples_card_eq_sum_fiber {q : ℕ} (A B : Finset (ZMod q)) :
    (collinearTriples A B).card = ∑ x1 ∈ A, (fiber A B x1).card := by
  classical
  let T := collinearTriples A B
  have hfilt : (T.filter fun p => p.2.2 ∈ A).card = ∑ x1 ∈ A, (fiber A B x1).card :=
    slice_card_eq_sum A B (subset_refl A)
  have hT : T.filter (fun p => p.2.2 ∈ A) = T := by
    ext p
    simp only [mem_filter, and_iff_left_iff_imp]
    intro hp
    exact triple_third_mem hp
  rw [← hfilt, hT]

lemma fiber_card_le {q : ℕ} (A B : Finset (ZMod q)) (x1 : ZMod q) :
    (fiber A B x1).card ≤ B.card * A.card := by
  classical
  exact le_trans (card_filter_le _ _) (by rw [card_product])

theorem popular_fiber_subset {q : ℕ} (A B : Finset (ZMod q)) :
    ∃ A' ⊆ A,
      (∀ x1 ∈ A',
        ((collinearTriples A B).card : ℝ) ≤
          ((fiber A B x1).card : ℝ) * 2 * (A.card : ℝ)) ∧
      ((collinearTriples A B).card : ℝ) ≤
        (((collinearTriples A B).filter fun p => p.2.2 ∈ A').card : ℝ) * 2 ∧
      ((collinearTriples A B).card : ℝ) ≤
        (A'.card : ℝ) * (A.card : ℝ) * (B.card : ℝ) * 2 := by
  classical
  let T := collinearTriples A B
  let f : ZMod q → ℕ := fun x1 => (fiber A B x1).card
  let A' : Finset (ZMod q) := A.filter fun x1 => T.card ≤ f x1 * 2 * A.card
  have hsub : A' ⊆ A := filter_subset _ _
  let S : Finset (ZMod q) := A \ A'
  have hsum : ∑ x ∈ A, f x = T.card := (triples_card_eq_sum_fiber A B).symm
  have hsplit : ∑ x ∈ S, f x + ∑ x ∈ A', f x = T.card := by
    simpa [S] using (Finset.sum_sdiff hsub).trans hsum
  have hstrict : ∀ x ∈ S, f x * 2 * A.card < T.card := by
    intro x hx
    rw [mem_sdiff] at hx
    have hnot : ¬ T.card ≤ f x * 2 * A.card := by
      intro hle
      exact hx.2 (mem_filter.mpr ⟨hx.1, hle⟩)
    exact Nat.lt_of_not_ge hnot
  have hSA : S ⊆ A := fun _ hx => (mem_sdiff.mp hx).1
  have hSle : 2 * ∑ x ∈ S, f x ≤ T.card := by
    by_cases hSe : S = ∅
    · simp [hSe]
    · have hSne : S.Nonempty := nonempty_of_ne_empty hSe
      have hApos : 0 < A.card :=
        lt_of_lt_of_le (card_pos.mpr hSne) (card_le_card hSA)
      have hTpos : 0 < T.card := by
        obtain ⟨x, hx⟩ := hSne
        have := hstrict x hx
        exact Nat.pos_of_ne_zero (fun h0 => by simp [h0] at this)
      have hsumle :
          ∑ x ∈ S, f x * 2 * A.card ≤ ∑ x ∈ S, (T.card - 1) := by
        refine sum_le_sum ?_
        intro x hx
        exact Nat.le_sub_one_of_lt (hstrict x hx)
      have hbound :
          (∑ x ∈ S, f x) * 2 * A.card ≤ (T.card - 1) * A.card := by
        calc
          (∑ x ∈ S, f x) * 2 * A.card = (∑ x ∈ S, f x) * (2 * A.card) := by
            rw [mul_assoc]
          _ = ∑ x ∈ S, f x * (2 * A.card) := by rw [sum_mul]
          _ = ∑ x ∈ S, f x * 2 * A.card := by simp_rw [← mul_assoc]
          _ ≤ ∑ x ∈ S, (T.card - 1) := hsumle
          _ = S.card * (T.card - 1) := by rw [sum_const, Nat.nsmul_eq_mul]
          _ = (T.card - 1) * S.card := by rw [mul_comm]
          _ ≤ (T.card - 1) * A.card :=
            Nat.mul_le_mul_left _ (card_le_card hSA)
      have hmul : (∑ x ∈ S, f x) * 2 ≤ T.card - 1 :=
        Nat.le_of_mul_le_mul_right hbound hApos
      have htwo : 2 * ∑ x ∈ S, f x ≤ T.card - 1 := by
        rwa [mul_comm] at hmul
      exact le_trans htwo (Nat.sub_le _ _)
  have hhalfNat : T.card ≤ 2 * ∑ x ∈ A', f x := by
    have hsumS : ∑ x ∈ S, f x ≤ ∑ x ∈ A', f x := by
      have htwice : ∑ x ∈ S, f x + ∑ x ∈ S, f x ≤ ∑ x ∈ S, f x + ∑ x ∈ A', f x := by
        simpa [Nat.two_mul] using (show 2 * ∑ x ∈ S, f x ≤ T.card from hSle).trans_eq
          hsplit.symm
      exact Nat.le_of_add_le_add_left htwice
    calc
      T.card = ∑ x ∈ S, f x + ∑ x ∈ A', f x := hsplit.symm
      _ ≤ ∑ x ∈ A', f x + ∑ x ∈ A', f x := Nat.add_le_add hsumS le_rfl
      _ = 2 * ∑ x ∈ A', f x := (Nat.two_mul _).symm
  have hfilter : (T.filter fun p => p.2.2 ∈ A').card = ∑ x ∈ A', f x := by
    simpa [T, f] using slice_card_eq_sum A B hsub
  have hsumA' : ∑ x ∈ A', f x ≤ A'.card * (B.card * A.card) := by
    calc
      ∑ x ∈ A', f x ≤ ∑ _x ∈ A', (B.card * A.card) := by
        refine sum_le_sum ?_
        intro x _
        simpa [f] using fiber_card_le A B x
      _ = A'.card * (B.card * A.card) := by rw [sum_const, Nat.nsmul_eq_mul]
  refine ⟨A', hsub, ?_, ?_, ?_⟩
  · intro x1 hx1
    rw [mem_filter] at hx1
    have hle : T.card ≤ f x1 * 2 * A.card := hx1.2
    have hcast : (T.card : ℝ) ≤ ((f x1 * 2 * A.card : ℕ) : ℝ) := Nat.cast_le.mpr hle
    simpa [T, f, Nat.cast_mul, mul_assoc] using hcast
  · have hle : T.card ≤ (T.filter fun p => p.2.2 ∈ A').card * 2 := by
      rw [hfilter]
      simpa [Nat.mul_comm] using hhalfNat
    have hcast : (T.card : ℝ) ≤ ((((T.filter fun p => p.2.2 ∈ A').card) * 2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hle
    simpa [T, Nat.cast_mul] using hcast
  · have hNat : (T.card : ℝ) ≤ 2 * ((∑ x ∈ A', f x : ℕ) : ℝ) := by
      exact_mod_cast hhalfNat
    have hFib : ((∑ x ∈ A', f x : ℕ) : ℝ) ≤
        (A'.card : ℝ) * (B.card : ℝ) * (A.card : ℝ) := by
      have hle : ((∑ x ∈ A', f x : ℕ) : ℝ) ≤ ((A'.card * (B.card * A.card) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hsumA'
      simpa [Nat.cast_mul, mul_assoc] using hle
    calc
      (T.card : ℝ) ≤ 2 * ((∑ x ∈ A', f x : ℕ) : ℝ) := hNat
      _ ≤ 2 * ((A'.card : ℝ) * (B.card : ℝ) * (A.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hFib (by norm_num : (0 : ℝ) ≤ 2)
      _ = (A'.card : ℝ) * (A.card : ℝ) * (B.card : ℝ) * 2 := by ring

end Impl.Incidence.GridPopularSlice
