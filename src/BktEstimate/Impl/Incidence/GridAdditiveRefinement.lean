import BktEstimate.Specs.MainStatement
import BktEstimate.Impl.Incidence.GridPopularSlice
import BktEstimate.Impl.Incidence.GridPopularSlope
import BktEstimate.Impl.Incidence.GridAdditiveSumset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Additive refinement of a grid

Quantitative form of BKT (15)–(18). First restrict the last coordinate of a
triple to popular fibers, then apply additive BSG inside this restriction.
-/

namespace Impl.Incidence.GridAdditiveRefinement

open Impl.Incidence.GridPopularSlice

/-- Averaging over at most `L * H` choices after losing at most half the triples.
This applies both to individual fibers and to the graph of a popular slope. -/
private lemma pair_scale {H L T u y : ℝ} (hH : 0 < H) (hL : 2 ≤ L)
    (hT : H ^ 3 ≤ L * T) (hu : 0 ≤ u) (hy' : y ≤ L * H)
    (hcount : T ≤ u * y * 2) : H ^ 2 ≤ L ^ 3 * u := by
  have hL0 : 0 < L := by linarith
  apply le_of_mul_le_mul_right _ hH
  calc
    H ^ 2 * H = H ^ 3 := by ring
    _ ≤ L * T := hT
    _ ≤ L * (u * y * 2) := by gcongr
    _ ≤ L * (u * (L * H) * L) := by gcongr
    _ = L ^ 3 * u * H := by ring

/-- With `K = L^5`, absorb the two BSG constants and the loss in passing
from the ambient size `a` to the retained size `r` into one power of `L`. -/
private lemma bsg_scale {H L c C a r x s : ℝ}
    (hH : 0 < H) (hL : 1 ≤ L) (hc : 0 < c)
    (hcl : 1 / c ≤ L) (hCl : C ≤ L) (ha : 0 ≤ a) (ha' : a ≤ L * H)
    (hr : 0 < r) (hr' : H ≤ L ^ 4 * r) (hx : 0 ≤ x)
    (hsize : c * (L ^ 5) ^ (-C) * r ≤ x)
    (hsum : s ≤ C * (L ^ 5) ^ C * a ^ 3 / r ^ 2) :
    H ≤ L ^ (5 * C + 12) * x ∧ s ≤ L ^ (5 * C + 12) * H := by
  have hL0 := zero_lt_one.trans_le hL
  have hK : 0 < L ^ 5 := by positivity
  have hQ := Real.rpow_pos_of_pos hK C
  have hpow : L ^ (5 * C + 12) = (L ^ 5) ^ C * L ^ 12 := by
    rw [Real.rpow_add hL0]
    exact congrArg₂ (· * ·)
      (by simpa only [Nat.cast_ofNat] using Real.rpow_natCast_mul hL0.le 5 C)
      (by simpa only [Nat.cast_ofNat] using Real.rpow_natCast L 12)
  rw [hpow]
  constructor
  · have hcr : c * r ≤ (L ^ 5) ^ C * x := by
      apply (div_le_iff₀' hQ).mp
      rw [Real.rpow_neg hK.le] at hsize
      rw [div_eq_mul_inv, mul_right_comm]
      exact hsize
    have hLc : 1 ≤ L * c := (div_le_iff₀ hc).mp hcl
    calc
      H ≤ L ^ 4 * r := hr'
      _ = L ^ 4 * (1 * r) := by rw [one_mul]
      _ ≤ L ^ 4 * (L * c * r) := by gcongr
      _ = L ^ 5 * (c * r) := by ring
      _ ≤ L ^ 5 * ((L ^ 5) ^ C * x) := by gcongr
      _ = (L ^ 5) ^ C * L ^ 5 * x := by ring
      _ ≤ (L ^ 5) ^ C * L ^ 12 * x := by
        have hp : L ^ 5 ≤ L ^ 12 := pow_le_pow_right₀ hL (by norm_num)
        gcongr
  · refine hsum.trans ((div_le_iff₀ (pow_pos hr 2)).mpr ?_)
    calc
      C * (L ^ 5) ^ C * a ^ 3 ≤ L * (L ^ 5) ^ C * (L * H) ^ 3 := by gcongr
      _ = (L ^ 5) ^ C * L ^ 4 * H * H ^ 2 := by ring
      _ ≤ (L ^ 5) ^ C * L ^ 4 * H * (L ^ 4 * r) ^ 2 := by gcongr
      _ = (L ^ 5) ^ C * L ^ 12 * H * r ^ 2 := by ring

/-- A large subset with a small sumset whose points all retain many pairs
in the original grid. The exponent and threshold are uniform in both scales. -/
theorem refine_with_popular_fibers :
    ∃ D L₀ : ℝ, 1 ≤ D ∧ 2 ≤ L₀ ∧
      ∀ (q : ℕ) [Fact q.Prime] (A B : Finset (ZMod q)) (H L : ℝ),
        0 < H → L₀ ≤ L →
        (A.card : ℝ) ≤ L * H → (B.card : ℝ) ≤ L * H →
        H ^ 3 ≤ L * ((collinearTriples A B).card : ℝ) →
        ∃ X ⊆ A, H ≤ L ^ D * (X.card : ℝ) ∧
          ((Specs.MainStatement.sumset X X).card : ℝ) ≤ L ^ D * H ∧
          ∀ x ∈ X, H ^ 2 ≤ L ^ D * ((fiber A B x).card : ℝ) := by
  obtain ⟨c, C, hc, hC, hBSG⟩ := Impl.Incidence.GridAdditiveSumset.small_sumset_from_slope
  refine ⟨5 * C + 12, max 2 (max C (1 / c)), by linarith, le_max_left _ _, ?_⟩
  intro q _ A B H L hH hL hA hB hT
  obtain ⟨hL2, hconst⟩ := max_le_iff.mp hL
  obtain ⟨hCl, hcl⟩ := max_le_iff.mp hconst
  have hL1 : 1 ≤ L := by linarith only [hL2]
  have hL0 := zero_lt_one.trans_le hL1
  -- BKT (16) and (17): keep at least half the triples on popular endpoints.
  obtain ⟨A', hsub, hfiber, hret, hvol⟩ := Impl.Incidence.GridPopularSlice.popular_fiber_subset A B
  have hlarge : H ≤ L ^ 4 * (A'.card : ℝ) := by
    apply le_of_mul_le_mul_right _ hH
    calc
      H * H = H ^ 2 := by ring
      _ ≤ L ^ 3 * ((A'.card : ℝ) * A.card) :=
        pair_scale hH hL2 hT (by positivity) hB hvol
      _ ≤ L ^ 3 * ((A'.card : ℝ) * (L * H)) := by gcongr
      _ = L ^ 4 * (A'.card : ℝ) * H := by ring
  have hr : 0 < (A'.card : ℝ) :=
    pos_of_mul_pos_right (hH.trans_le hlarge) (by positivity)
  have hne : A'.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hr)
  have hTpos : 0 < ((collinearTriples A B).card : ℝ) :=
    pos_of_mul_pos_right ((pow_pos hH 3).trans_le hT) hL0.le
  have hretpos := pos_of_mul_pos_left (hTpos.trans_le hret) (by norm_num)
  obtain ⟨t, _, ht0, ht1, hgraph⟩ :=
    Impl.Incidence.GridPopularSlope.exists_popular_slope A A' B hretpos
  -- At this slope the graph has density at least 1 / L^5 in A × A'.
  let G := (A ×ˢ A').filter fun p => (1 - t) * p.1 + t * p.2 ∈ A
  have hG : H ^ 2 ≤ L ^ 3 * (G.card : ℝ) :=
    pair_scale hH hL2 hT (by positivity) hB
      (hret.trans (mul_le_mul_of_nonneg_right hgraph (by norm_num)))
  have hA' : (A'.card : ℝ) ≤ L * H :=
    (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hA
  have hdense : (A.card : ℝ) * A'.card ≤ (G.card : ℝ) * L ^ 5 := by
    calc
      (A.card : ℝ) * A'.card ≤ (L * H) * (L * H) := by gcongr
      _ = L ^ 2 * H ^ 2 := by ring
      _ ≤ L ^ 2 * (L ^ 3 * (G.card : ℝ)) := by gcongr
      _ = (G.card : ℝ) * L ^ 5 := by ring
  -- Apply (18) inside A', so every point of the output keeps its fiber bound.
  obtain ⟨X, hX, _, hsize, hsum⟩ :=
    hBSG A A' t (L ^ 5) hsub ht0 ht1 (hne.mono hsub) hne (one_le_pow₀ hL1) hdense
  obtain ⟨hXsize, hXsum⟩ :=
    bsg_scale hH hL1 hc hcl hCl (by positivity) hA hr hlarge (by positivity) hsize hsum
  refine ⟨X, hX.trans hsub, hXsize, hXsum, ?_⟩
  intro x hx
  have hf := hfiber x (hX hx)
  rw [mul_right_comm] at hf
  have hpow : L ^ 3 ≤ L ^ (5 * C + 12) := by
    have h := Real.rpow_le_rpow_of_exponent_le hL1
      (show (3 : ℝ) ≤ 5 * C + 12 by linarith only [hC])
    rwa [show (3 : ℝ) = ↑(3 : ℕ) by norm_num, Real.rpow_natCast] at h
  exact (pair_scale hH hL2 hT (by positivity) hA hf).trans
    (mul_le_mul_of_nonneg_right hpow (by positivity))

end Impl.Incidence.GridAdditiveRefinement
