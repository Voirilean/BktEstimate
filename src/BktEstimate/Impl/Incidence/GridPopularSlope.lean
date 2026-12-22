import BktEstimate.Impl.Incidence.GridPopularSlice
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic

/-!
# Popular slope among collinear triples

If the slice of `collinearTriples A B` with third coordinate in `A'` is nonempty,
some slope `t₀ ∈ B \ {0, 1}` meets at least the average number of pairs
`(x₀, x₁) ∈ A × A'` with `(1 - t₀) * x₀ + t₀ * x₁ ∈ A`.
-/

namespace Impl.Incidence.GridPopularSlope

open Finset

theorem exists_popular_slope :
    ∀ {q : ℕ} (A A' B : Finset (ZMod q)),
      0 < (((Impl.Incidence.GridPopularSlice.collinearTriples A B).filter
        fun p => p.2.2 ∈ A').card : ℝ) →
      ∃ t0 ∈ B, t0 ≠ 0 ∧ t0 ≠ 1 ∧
        (((Impl.Incidence.GridPopularSlice.collinearTriples A B).filter
          fun p => p.2.2 ∈ A').card : ℝ) ≤
          (((A ×ˢ A').filter fun p => (1 - t0) * p.1 + t0 * p.2 ∈ A).card : ℝ) *
            (B.card : ℝ) := by
  intro q A A' B hpos
  classical
  let T := Impl.Incidence.GridPopularSlice.collinearTriples A B
  let S := T.filter fun p => p.2.2 ∈ A'
  have hScard : 0 < S.card := Nat.cast_pos.mp hpos
  have hBne : B.Nonempty := by
    obtain ⟨p, hp⟩ := card_pos.mp hScard
    rcases p with ⟨t, x0, x1⟩
    have hpT : (t, x0, x1) ∈ T := (mem_filter.mp hp).1
    exact ⟨t, (Impl.Incidence.GridPopularSlice.mem_collinearTriples.mp hpT).1⟩
  have hsum : S.card = ∑ t ∈ B, (S.filter fun p => p.1 = t).card := by
    have hdisj :
        (B : Set (ZMod q)).PairwiseDisjoint fun t => S.filter fun p => p.1 = t := by
      intro t _ u _ htu
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp
      rw [mem_filter] at hp ⊢
      intro hu
      exact htu (hp.2.symm.trans hu.2)
    have hunion : S = B.biUnion fun t => S.filter fun p => p.1 = t := by
      ext p
      constructor
      · intro hp
        have ht : p.1 ∈ B := by
          rcases p with ⟨t, x0, x1⟩
          have hpT : (t, x0, x1) ∈ T := (mem_filter.mp hp).1
          exact (Impl.Incidence.GridPopularSlice.mem_collinearTriples.mp hpT).1
        rw [mem_biUnion]
        exact ⟨p.1, ht, mem_filter.mpr ⟨hp, rfl⟩⟩
      · intro hp
        rw [mem_biUnion] at hp
        rcases hp with ⟨t, _, hpfilt⟩
        exact (mem_filter.mp hpfilt).1
    have hcard := card_biUnion hdisj
    rw [← hunion] at hcard
    exact hcard
  obtain ⟨t0, ht0, hmax⟩ :=
    exists_max_image B (fun t => (S.filter fun p => p.1 = t).card) hBne
  have hlemax : S.card ≤ (S.filter fun p => p.1 = t0).card * B.card := by
    calc
      S.card = ∑ t ∈ B, (S.filter fun p => p.1 = t).card := hsum
      _ ≤ ∑ _t ∈ B, (S.filter fun p => p.1 = t0).card := by
        refine sum_le_sum ?_
        intro t ht
        exact hmax t ht
      _ = B.card * (S.filter fun p => p.1 = t0).card := by
        rw [sum_const, Nat.nsmul_eq_mul]
      _ = (S.filter fun p => p.1 = t0).card * B.card := Nat.mul_comm _ _
  let G := (A ×ˢ A').filter fun p => (1 - t0) * p.1 + t0 * p.2 ∈ A
  have hfib : (S.filter fun p => p.1 = t0).card ≤ G.card := by
    let emb : ZMod q × ZMod q × ZMod q → ZMod q × ZMod q := fun p => (p.2.1, p.2.2)
    have hinj : Set.InjOn emb ↑(S.filter fun p => p.1 = t0) := by
      intro p hp q hq hfeq
      simp only [mem_coe, mem_filter] at hp hq
      rcases p with ⟨tp, xp0, xp1⟩
      rcases q with ⟨tq, xq0, xq1⟩
      simp only [emb, Prod.mk.injEq] at hfeq
      obtain ⟨hx0, hx1⟩ := hfeq
      exact Prod.ext (hp.2.trans hq.2.symm) (Prod.ext hx0 hx1)
    have himage :
        (S.filter fun p => p.1 = t0).image emb ⊆ G := by
      intro p hp
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hp
      obtain ⟨hrS, hrt⟩ := mem_filter.mp hr
      rcases r with ⟨t, x0, x1⟩
      subst hrt
      obtain ⟨hrT, hx1A'⟩ := mem_filter.mp hrS
      obtain ⟨_htB, hx0A, _hx1A, _hne0, _hne1, hcomb⟩ :=
        Impl.Incidence.GridPopularSlice.mem_collinearTriples.mp hrT
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hx0A, hx1A'⟩, hcomb⟩
    have hcard : ((S.filter fun p => p.1 = t0).image emb).card =
        (S.filter fun p => p.1 = t0).card :=
      card_image_of_injOn hinj
    exact hcard.symm.trans_le (card_le_card himage)
  have hfiber_pos : 0 < (S.filter fun p => p.1 = t0).card := by
    have hmul : 0 < (S.filter fun p => p.1 = t0).card * B.card :=
      lt_of_lt_of_le hScard hlemax
    refine Nat.pos_of_ne_zero ?_
    intro hz
    rw [hz, Nat.zero_mul] at hmul
    exact lt_irrefl _ hmul
  obtain ⟨p, hp⟩ := card_pos.mp hfiber_pos
  rcases p with ⟨t, x0, x1⟩
  have ht_eq : t = t0 := (mem_filter.mp hp).2
  have hpS : (t, x0, x1) ∈ S := (mem_filter.mp hp).1
  have hpT : (t, x0, x1) ∈ T := (mem_filter.mp hpS).1
  have htrip := Impl.Incidence.GridPopularSlice.mem_collinearTriples.mp hpT
  have ht0_ne0 : t0 ≠ 0 := ht_eq ▸ htrip.2.2.2.1
  have ht0_ne1 : t0 ≠ 1 := ht_eq ▸ htrip.2.2.2.2.1
  have hNat : S.card ≤ G.card * B.card :=
    le_trans hlemax (Nat.mul_le_mul_right _ hfib)
  have hreal : (S.card : ℝ) ≤ (G.card : ℝ) * (B.card : ℝ) := by
    have hcast : (S.card : ℝ) ≤ ((G.card * B.card : ℕ) : ℝ) := Nat.cast_le.mpr hNat
    simpa [Nat.cast_mul] using hcast
  exact ⟨t0, ht0, ht0_ne0, ht0_ne1, hreal⟩

end Impl.Incidence.GridPopularSlope
