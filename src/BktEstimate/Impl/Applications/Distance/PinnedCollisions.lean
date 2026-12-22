import BktEstimate.Specs.MainStatement
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Impl.Applications.Distance.PinnedCollisions

open Specs.MainStatement Finset

variable {F : Type} [Field F] [DecidableEq F] (P : Finset (F × F))

/-- For a fixed centre, count pairs on the same distance fibre, including the diagonal. -/
private theorem centre_bound (x : F × F) (hx : x ∈ P) :
    P.card ^ 2 ≤ (distanceSet P).card *
      ∑ u ∈ P, (P.filter fun a => sqDist x a = sqDist x u).card := by
  let m (r : F) := (P.filter fun a => sqDist x a = r).card
  have hmap : ∀ a ∈ P, sqDist x a ∈ distanceSet P := by
    intro a ha
    exact mem_image.mpr ⟨(x, a), mem_product.mpr ⟨hx, ha⟩, rfl⟩
  have htotal : P.card = ∑ r ∈ distanceSet P, m r :=
    card_eq_sum_card_fiberwise hmap
  have hpairs : (∑ r ∈ distanceSet P, m r ^ 2) = ∑ u ∈ P, m (sqDist x u) := by
    simpa only [sum_const, smul_eq_mul, sq, m] using sum_fiberwise_of_maps_to' hmap m
  calc
    P.card ^ 2 = (∑ r ∈ distanceSet P, m r) ^ 2 := congrArg (· ^ 2) htotal
    _ ≤ (distanceSet P).card * ∑ r ∈ distanceSet P, m r ^ 2 := by
      simpa using sum_mul_sq_le_sq_mul_sq (distanceSet P) (fun _ => 1) m
    _ = _ := congrArg ((distanceSet P).card * ·) hpairs

/-- For a fixed pivot, exactly one endpoint per centre is diagonal. -/
private theorem separate_diagonal (u : F × F) (hu : u ∈ P) :
    (∑ x ∈ P, (P.filter fun a => sqDist x a = sqDist x u).card) =
      P.card + ((P ×ˢ (P.erase u)).filter
        (fun xa => sqDist xa.1 xa.2 = sqDist xa.1 u)).card := by
  rw [card_filter, sum_product]
  calc
    _ = ∑ x ∈ P, (1 + ∑ a ∈ P.erase u, if sqDist x a = sqDist x u then 1 else 0) := by
      refine sum_congr rfl fun x _ => ?_
      rw [card_filter]
      simpa only [if_pos rfl] using
        (add_sum_erase P (fun a => if sqDist x a = sqDist x u then 1 else 0) hu).symm
    _ = _ := by rw [sum_add_distrib]; simp

/-- Average the ordered collisions over pivots, retaining the exact diagonal term. -/
theorem exists_pivot_with_many_collisions (hP : P.Nonempty) :
    ∃ u ∈ P, P.card ^ 2 ≤ (distanceSet P).card *
      (P.card + ((P ×ˢ (P.erase u)).filter
        (fun xa => sqDist xa.1 xa.2 = sqDist xa.1 u)).card) := by
  have hsum := sum_le_sum (s := P) (centre_bound P)
  rw [← mul_sum, sum_comm, mul_sum] at hsum
  by_contra! h
  refine (not_lt_of_ge hsum) (sum_lt_sum_of_nonempty hP fun u hu => ?_)
  rw [separate_diagonal P u hu]
  exact h u hu

end Impl.Applications.Distance.PinnedCollisions
