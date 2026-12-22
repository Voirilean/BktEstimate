import BktEstimate.Specs.MainStatement
import BktEstimate.Impl.Combinatorics.SumsetFoundations
import BktEstimate.Impl.Incidence.ProdSetAlgebra
import Mathlib.Tactic

namespace Impl.Incidence.SamplingRowsForProductGrowth

open Specs.MainStatement (prodset)
open scoped BigOperators

/-- Removing a row of maximum weight can only decrease the average weight. -/
private lemma sample_weight {α : Type*} [DecidableEq α] (w : α → ℕ)
    (U : Finset α) (t : ℕ) (ht : 1 ≤ t) (htu : t ≤ U.card) :
    ∃ A ⊆ U, A.card = t ∧ U.card * (∑ a ∈ A, w a) ≤ t * ∑ a ∈ U, w a := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hfull : t = U.card
    · exact ⟨U, Finset.Subset.refl _, hfull.symm, by rw [hfull]⟩
    obtain ⟨x, hx, hmax⟩ := U.exists_max_image w (Finset.card_pos.mp (by omega))
    let R := U.erase x
    have hRU : R ⊆ U := Finset.erase_subset _ _
    have hn : R.card + 1 = U.card := by
      dsimp [R]
      rw [Finset.card_erase_of_mem hx]
      omega
    have hsum : (∑ a ∈ R, w a) + w x = ∑ a ∈ U, w a := U.sum_erase_add w hx
    have hmaxsum : (∑ a ∈ R, w a) ≤ R.card * w x := calc
      _ ≤ ∑ _a ∈ R, w x := Finset.sum_le_sum fun a ha => hmax a (hRU ha)
      _ = _ := by simp
    have havg : U.card * (∑ a ∈ R, w a) ≤ R.card * ∑ a ∈ U, w a := by
      rw [← hn, ← hsum]
      nlinarith only [hmaxsum]
    obtain ⟨A, hAR, hAt, hwt⟩ := ih R (Finset.erase_ssubset hx) (by omega)
    refine ⟨A, fun a ha => hRU (hAR ha), hAt, Nat.le_of_mul_le_mul_left ?_ (show 0 < R.card by omega)⟩
    calc
      R.card * (U.card * (∑ a ∈ A, w a)) = U.card * (R.card * (∑ a ∈ A, w a)) := by ring
      _ ≤ U.card * (t * ∑ a ∈ R, w a) := Nat.mul_le_mul_left _ hwt
      _ = t * (U.card * ∑ a ∈ R, w a) := by ring
      _ ≤ t * (R.card * ∑ a ∈ U, w a) := Nat.mul_le_mul_left _ havg
      _ = R.card * (t * ∑ a ∈ U, w a) := by ring

private def exceptions {α : Type*} [Mul α] [DecidableEq α] (A V S : Finset α) :=
  (A ×ˢ V).filter fun p => p.1 * p.2 ∉ S

private lemma card_exceptions {α : Type*} [Mul α] [DecidableEq α] (A V S : Finset α) :
    (exceptions A V S).card = ∑ a ∈ A, (V.filter fun v => a * v ∉ S).card := by
  simp only [exceptions, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]

theorem sample_rows_by_exception_count {α : Type} [CommGroup α] [DecidableEq α]
    (U V S : Finset α) (t : ℕ) (ht : 1 ≤ t) (htu : t ≤ U.card) :
    let E := (U ×ˢ V).filter fun p => p.1 * p.2 ∉ S
    ∃ A ⊆ U, A.card = t ∧
      U.card * (prodset A V).card ≤ U.card * S.card + t * E.card := by
  obtain ⟨A, hAU, hAt, hwt⟩ := sample_weight (fun a => (V.filter fun v => a * v ∉ S).card) U t ht htu
  rw [← card_exceptions, ← card_exceptions] at hwt
  let L := (exceptions A V S).image fun p => p.1 * p.2
  have hsub : prodset A V ⊆ S ∪ L := by
    intro z hz
    by_cases hzS : z ∈ S
    · exact Finset.mem_union_left _ hzS
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hzS⟩, rfl⟩)
  have hcard : (prodset A V).card ≤ S.card + (exceptions A V S).card := calc
    _ ≤ (S ∪ L).card := Finset.card_le_card hsub
    _ ≤ S.card + L.card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left Finset.card_image_le _
  refine ⟨A, hAU, hAt, ?_⟩
  calc
    _ ≤ U.card * (S.card + (exceptions A V S).card) := Nat.mul_le_mul_left _ hcard
    _ = U.card * S.card + U.card * (exceptions A V S).card := Nat.mul_add _ _ _
    _ ≤ _ := Nat.add_le_add_left hwt _

theorem product_bound_of_few_exceptions {α : Type} [CommGroup α] [DecidableEq α]
    (U V S : Finset α) (K : ℝ) :
    let E := (U ×ˢ V).filter fun p => p.1 * p.2 ∉ S
    U.Nonempty → V.Nonempty → 1 ≤ K →
    (V.card : ℝ) ≤ 2 * K * (S.card : ℝ) →
    (S.card : ℝ) ≤ (U.card : ℝ) * (V.card : ℝ) →
    (E.card : ℝ) * (V.card : ℝ) ≤ (S.card : ℝ) ^ 2 →
    ((prodset V V).card : ℝ) * ((U.card : ℝ) * (V.card : ℝ)) ≤
      18 * K * (S.card : ℝ) ^ 3 := by
  intro E hU hV hK hvS hsUV heV
  let u : ℝ := U.card
  let v : ℝ := V.card
  let s : ℝ := S.card
  let e : ℝ := E.card
  change v ≤ 2 * K * s at hvS
  change s ≤ u * v at hsUV
  change e * v ≤ s ^ 2 at heV
  have hu : 0 < u := Nat.cast_pos.mpr hU.card_pos
  have hv : 0 < v := Nat.cast_pos.mpr hV.card_pos
  have hd : 0 < 2 * K * s := hv.trans_le hvS
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hs : 0 < s := pos_of_mul_pos_right hd (by positivity)
  have he₀ : 0 ≤ e := Nat.cast_nonneg _
  let x := u * v / (2 * K * s)
  let t := ⌈x⌉₊
  have hx : 0 < x := div_pos (mul_pos hu hv) hd
  have ht : 1 ≤ t := Nat.ceil_pos.mpr hx
  have htu : t ≤ U.card := Nat.ceil_le.mpr ((div_le_iff₀ hd).mpr
    (mul_le_mul_of_nonneg_left hvS hu.le))
  have hround : (t : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx.le).le
  have huv : u * v ≤ (t : ℝ) * (2 * K * s) := (div_le_iff₀ hd).mp (Nat.le_ceil x)
  have he : e ≤ u * s := (mul_le_mul_right hv).mp <| calc
    e * v ≤ s ^ 2 := heV
    _ = s * s := by ring
    _ ≤ s * (u * v) := mul_le_mul_of_nonneg_left hsUV hs.le
    _ = (u * s) * v := by ring
  have hxe : x * e ≤ u * s := by
    dsimp only [x]
    rw [div_mul_eq_mul_div, div_le_iff₀ hd]
    calc
      u * v * e = u * (e * v) := by ring
      _ ≤ u * s ^ 2 := mul_le_mul_of_nonneg_left heV hu.le
      _ = (u * s) * s := by ring
      _ ≤ (u * s) * (2 * K * s) := mul_le_mul_of_nonneg_left
        (by nlinarith only [mul_le_mul_of_nonneg_right hK hs.le, hs.le]) (mul_nonneg hu.le hs.le)
  obtain ⟨A, _, hAt, hsample⟩ := sample_rows_by_exception_count U V S t ht htu
  let p : ℝ := (prodset A V).card
  have hsample' : u * p ≤ u * s + (t : ℝ) * e := by
    dsimp only [u, p, s, e]
    exact_mod_cast hsample
  have hp : p ≤ 3 * s := (mul_le_mul_left hu).mp <| calc
    u * p ≤ u * s + (t : ℝ) * e := hsample'
    _ ≤ u * s + (x + 1) * e := add_le_add_left (mul_le_mul_of_nonneg_right hround he₀) _
    _ ≤ u * (3 * s) := by nlinarith only [hxe, he]
  have htpos : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  have hgrowth : ((prodset A V).card : ℝ) ≤ (3 * s / t) * (A.card : ℝ) := by
    rw [hAt, div_mul_cancel₀ _ htpos.ne']
    exact hp
  have hpr :=
    Impl.Combinatorics.SumsetFoundations.plunnecke_ruzsa_mul A V (3 * s / t) hA hV hgrowth 2 0
  rw [Impl.Incidence.ProdSetAlgebra.iterProd_two_prodset, Nat.add_zero, hAt] at hpr
  let d : ℝ := (prodset V V).card
  have hdt : d * t ≤ (3 * s) ^ 2 := calc
    _ ≤ ((3 * s / t) ^ 2 * t) * t := mul_le_mul_of_nonneg_right hpr htpos.le
    _ = _ := by
      field_simp [htpos.ne']
      ring
  calc
    d * (u * v) ≤ d * (t * (2 * K * s)) := mul_le_mul_of_nonneg_left huv (Nat.cast_nonneg _)
    _ = (d * t) * (2 * K * s) := by ring
    _ ≤ (3 * s) ^ 2 * (2 * K * s) := mul_le_mul_of_nonneg_right hdt hd.le
    _ = 18 * K * s ^ 3 := by ring

end Impl.Incidence.SamplingRowsForProductGrowth
