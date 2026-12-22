import BktEstimate.Impl.Incidence.ProdSetAlgebra
import Mathlib.Tactic

namespace Impl.Incidence.HorizontalProductWitnesses

open Finset
open Specs.MainStatement (prodset)
open Impl.Incidence.ProdSetAlgebra (mem_prodset)

variable {α : Type} [CommGroup α] [DecidableEq α]

private def neighbors (A S : Finset α) (w : α) : Finset α :=
  A.filter fun a => a * w ∈ S

private lemma select_columns (A V S : Finset α) (K : ℝ)
    (hA : A.Nonempty) (hK : 1 ≤ K)
    (hRows : ∀ a ∈ A, (V.card : ℝ) ≤
      ((V.filter fun w => a * w ∈ S).card : ℝ) * (2 * K)) :
    ∃ W ⊆ V, (V.card : ℝ) ≤ (4 * K) * W.card ∧
      ∀ w ∈ W, (A.card : ℝ) ≤ ((neighbors A S w).card : ℝ) * (4 * K) := by
  classical
  let d (w : α) : ℝ := (neighbors A S w).card
  let W := V.filter fun w => (A.card : ℝ) ≤ d w * (4 * K)
  refine ⟨W, filter_subset _ _, ?_, fun _ hw => (mem_filter.mp hw).2⟩
  have hCount : ∑ a ∈ A, (V.filter fun w => a * w ∈ S).card =
      ∑ w ∈ V, (neighbors A S w).card := by
    simp only [neighbors, card_filter]
    exact sum_comm
  have hTotal : (A.card : ℝ) * V.card ≤ (∑ w ∈ V, d w) * (2 * K) := by
    have hReal : (∑ a ∈ A, ((V.filter fun w => a * w ∈ S).card : ℝ)) =
        ∑ w ∈ V, d w := by
      dsimp only [d]
      exact_mod_cast hCount
    simpa only [sum_const, nsmul_eq_mul, ← sum_mul, hReal] using sum_le_sum hRows
  have hCap : (∑ w ∈ V, d w) * (4 * K) ≤
      (V.card : ℝ) * A.card + W.card * ((A.card : ℝ) * (4 * K)) := by
    rw [sum_mul]
    calc
      _ ≤ ∑ w ∈ V, ((A.card : ℝ) +
          if (A.card : ℝ) ≤ d w * (4 * K) then (A.card : ℝ) * (4 * K) else 0) := by
        refine sum_le_sum fun w _ => ?_
        split_ifs with h
        · have hd : d w ≤ (A.card : ℝ) := by
            exact Nat.cast_le.mpr (card_filter_le A (fun a => a * w ∈ S))
          exact (mul_le_mul_of_nonneg_right hd (by linarith)).trans
            (le_add_of_nonneg_left (Nat.cast_nonneg _))
        · simpa using (le_of_lt (lt_of_not_ge h))
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter]
        simp only [W, sum_const, nsmul_eq_mul]
  apply le_of_mul_le_mul_left (a := (A.card : ℝ)) _ (Nat.cast_pos.mpr hA.card_pos)
  linarith only [hTotal, hCap]

private lemma count_product_witnesses (A S W : Finset α) (K : ℝ) (hK : 1 ≤ K)
    (hDegree : ∀ w ∈ W, (A.card : ℝ) ≤ ((neighbors A S w).card : ℝ) * (4 * K)) :
    ((prodset W W).card : ℝ) * (A.card : ℝ) ^ 2 ≤
      16 * K ^ 2 * (S.card : ℝ) ^ 2 * ((prodset A A).card : ℝ) := by
  classical
  let T := S ×ˢ (S ×ˢ prodset A A)
  let label (t : α × α × α) := t.1 * t.2.1 / t.2.2
  let fiber (z : α) := T.filter fun t => label t = z
  have hFiber (z : α) (hz : z ∈ prodset W W) :
      (A.card : ℝ) ^ 2 ≤ ((fiber z).card : ℝ) * (16 * K ^ 2) := by
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_prodset.mp hz
    let encode (p : α × α) := (p.1 * u, p.2 * v, p.1 * p.2)
    have hInj : ((neighbors A S u) ×ˢ (neighbors A S v)).card ≤ (fiber (u * v)).card := by
      apply card_le_card_of_injOn encode
      · intro p hp
        obtain ⟨hp₁, hp₂⟩ := mem_product.mp hp
        obtain ⟨ha, has⟩ := mem_filter.mp hp₁
        obtain ⟨hb, hbs⟩ := mem_filter.mp hp₂
        refine mem_filter.mpr ⟨mem_product.mpr ⟨has, mem_product.mpr ⟨hbs, ?_⟩⟩, ?_⟩
        · exact mem_prodset.mpr ⟨_, ha, _, hb, rfl⟩
        · change (p.1 * u) * (p.2 * v) / (p.1 * p.2) = u * v
          calc
            _ = ((u * v) * (p.1 * p.2)) / (p.1 * p.2) := by
              congr 1
              ac_rfl
            _ = _ := by simp
      · intro p _ q _ heq
        change (p.1 * u, p.2 * v, p.1 * p.2) = (q.1 * u, q.2 * v, q.1 * q.2) at heq
        simp only [Prod.mk.injEq, mul_left_inj] at heq
        exact Prod.ext heq.1 heq.2.1
    rw [card_product] at hInj
    have hCards : ((neighbors A S u).card : ℝ) * (neighbors A S v).card ≤
        ((fiber (u * v)).card : ℝ) := by exact_mod_cast hInj
    have hPair := mul_le_mul (hDegree u hu) (hDegree v hv) (Nat.cast_nonneg _)
      (by positivity : 0 ≤ ((neighbors A S u).card : ℝ) * (4 * K))
    calc
      (A.card : ℝ) ^ 2 ≤ (((neighbors A S u).card : ℝ) * (neighbors A S v).card) *
          (16 * K ^ 2) := by linarith only [hPair]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCards (by positivity)
  have hSum : ∑ z ∈ prodset W W, (fiber z).card ≤ T.card := by
    dsimp only [fiber]
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le _ _
  have hSumReal : ∑ z ∈ prodset W W, ((fiber z).card : ℝ) ≤ (T.card : ℝ) := by
    exact_mod_cast hSum
  calc
    _ ≤ (∑ z ∈ prodset W W, ((fiber z).card : ℝ)) * (16 * K ^ 2) := by
      simpa only [sum_const, nsmul_eq_mul, ← sum_mul] using sum_le_sum hFiber
    _ ≤ (T.card : ℝ) * (16 * K ^ 2) := mul_le_mul_of_nonneg_right hSumReal (by positivity)
    _ = _ := by simp only [T, card_product, Nat.cast_mul]; ring

theorem popular_columns_product_bound (A V S : Finset α) (K : ℝ)
    (hA : A.Nonempty) (hV : V.Nonempty) (hK : 1 ≤ K)
    (hRows : ∀ a ∈ A, (V.card : ℝ) ≤
      ((V.filter fun w => a * w ∈ S).card : ℝ) * (2 * K)) :
    ∃ W ⊆ V, W.Nonempty ∧
      (V.card : ℝ) ≤ (4 * K) * (W.card : ℝ) ∧
      ((prodset W W).card : ℝ) * (A.card : ℝ) ^ 2 ≤
        16 * K ^ 2 * (S.card : ℝ) ^ 2 * ((prodset A A).card : ℝ) := by
  obtain ⟨W, hWV, hSize, hDegree⟩ := select_columns A V S K hA hK hRows
  refine ⟨W, hWV, ?_, hSize, count_product_witnesses A S W K hK hDegree⟩
  apply nonempty_of_ne_empty
  rintro rfl
  have hPos : (0 : ℝ) < V.card := Nat.cast_pos.mpr hV.card_pos
  exact (not_le_of_gt hPos) (by simpa using hSize)

end Impl.Incidence.HorizontalProductWitnesses
