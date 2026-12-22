import BktEstimate.Specs.WolffGeometry
import BktEstimate.Impl.Incidence.Theorem6_2
import BktEstimate.Impl.Applications.Wolff.AffineGeometry.Main
import BktEstimate.Impl.Applications.Wolff.PopularCore.Main
import BktEstimate.Impl.Applications.Wolff.Nonconcentration.Main
import BktEstimate.Impl.Applications.Wolff.BrushPopularity.Main
import BktEstimate.Impl.Applications.Wolff.ProjectiveEncoding.Main
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Impl.Applications.WolffAxiom3D

open Specs.MainStatement Specs.WolffGeometry
open Impl.Applications.Wolff.AffineGeometry.Main (line_card)
open Impl.Applications.Wolff.PopularCore.Main (popular_core)
open Impl.Applications.Wolff.Nonconcentration.Main (nonconcentration)
open Impl.Applications.Wolff.BrushPopularity.Main (popular_chart)
open Impl.Applications.Wolff.ProjectiveEncoding.Main (projective_encoding)
open scoped Classical

private lemma incidence_sum {F : Type} [Field F]
    (X : Finset (ProjPoint F)) (Y : Finset (ProjLine F)) :
    (projIncidences X Y : ℝ) = ∑ y ∈ Y, ((X.filter fun x => projIncident x y).card : ℝ) := by
  classical
  have h : projIncidences X Y = ∑ y ∈ Y, (X.filter fun x => projIncident x y).card := by
    simp only [projIncidences, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    exact Finset.sum_comm
  exact_mod_cast h

/-- Trim the line image to the field size, retaining enough distinct lines for
the incidence bound. Injectivity on stems preserves the hits of each retained line. -/
private lemma count_encoded {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {S H : Family F} {n D : ℝ} (hn : 0 < n) (hD : 1 ≤ D)
    (hsize : (Fintype.card F : ℝ) = n ^ 2) (hS : S.card ≤ Fintype.card F)
    (hH : n ^ 3 / D ^ 44 ≤ (H.card : ℝ))
    (hhits : ∀ h ∈ H, n / D ^ 34 ≤ ((hits S h).card : ℝ))
    (enc : Encoded S H (n * D ^ 13)) :
    ∃ (X : Finset (ProjPoint F)) (Y : Finset (ProjLine F)),
      X.card ≤ Fintype.card F ∧ Y.card ≤ Fintype.card F ∧
      n ^ 3 / D ^ 91 ≤ (projIncidences X Y : ℝ) := by
  classical
  obtain ⟨f, g, hf, hg, hmeet⟩ := enc
  let X := S.image f
  let Y₀ := H.image g
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hB : 0 < n * D ^ 13 := by positivity
  have hsum : (H.card : ℝ) = ∑ y ∈ Y₀, ((H.filter fun h => g h = y).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise (s := H) (t := Y₀)
      (fun h hh => Finset.mem_image_of_mem g hh)
  have hY₀ : n ^ 2 / D ^ 57 ≤ (Y₀.card : ℝ) := by
    apply le_of_mul_le_mul_right _ hB
    calc
      (n ^ 2 / D ^ 57) * (n * D ^ 13) = n ^ 3 / D ^ 44 := by
        field_simp [hD0.ne']
        ring
      _ ≤ (H.card : ℝ) := hH
      _ ≤ (Y₀.card : ℝ) * (n * D ^ 13) := by
        rw [hsum, ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun y _ => hg y
  have hcap : n ^ 2 / D ^ 57 ≤ (Fintype.card F : ℝ) := by
    rw [hsize]
    exact div_le_self (sq_nonneg n) (one_le_pow₀ hD)
  obtain ⟨Y, hYY, hYcap, hYlo⟩ :
      ∃ Y ⊆ Y₀, Y.card ≤ Fintype.card F ∧ n ^ 2 / D ^ 57 ≤ (Y.card : ℝ) := by
    by_cases h : Y₀.card ≤ Fintype.card F
    · exact ⟨Y₀, Finset.Subset.refl _, h, hY₀⟩
    · obtain ⟨Y, hYY, hY⟩ := Finset.exists_subset_card_eq (le_of_not_ge h)
      exact ⟨Y, hYY, hY.le, by rw [hY]; exact hcap⟩
  refine ⟨X, Y, Finset.card_image_le.trans hS, hYcap, ?_⟩
  have hline (y : ProjLine F) (hy : y ∈ Y) :
      n / D ^ 34 ≤ ((X.filter fun x => projIncident x y).card : ℝ) := by
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp (hYY hy)
    have hsub : (hits S h).image f ⊆ X.filter fun x => projIncident x (g h) := by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨htS, hit⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f htS, hmeet t htS h hh hit⟩
    have hinj : Set.InjOn f (↑(hits S h) : Set (Line F)) := by
      apply hf.mono
      intro t ht
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj] at hcard
    exact (hhits h hh).trans (Nat.cast_le.mpr hcard)
  calc
    n ^ 3 / D ^ 91 = (n ^ 2 / D ^ 57) * (n / D ^ 34) := by
      field_simp [hD0.ne']
      ring
    _ ≤ (Y.card : ℝ) * (n / D ^ 34) := mul_le_mul_of_nonneg_right hYlo (by positivity)
    _ ≤ ∑ y ∈ Y, ((X.filter fun x => projIncident x y).card : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hline
    _ = (projIncidences X Y : ℝ) := (incidence_sum X Y).symm

private lemma rpow_nat_mul (x a : ℝ) (k : ℕ) (hx : 0 ≤ x) :
    (x ^ a) ^ k = x ^ (a * (k : ℝ)) := by
  rw [Real.rpow_mul hx, Real.rpow_natCast]

theorem theorem8_1 : Theorem8_1_Prop := by
  classical
  obtain ⟨η, C, hη, hC, hst⟩ := Impl.Incidence.Theorem6_2.theorem6_2 1 zero_lt_one (by norm_num)
  let δ : ℝ := min (η / 184) (1 / 160)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδroom : δ ≤ 1 / 160 := min_le_right _ _
  have hδgain : 92 * δ < η := by
    have h : δ ≤ η / 184 := min_le_left _ _
    linarith
  refine ⟨δ, hδ, ?_⟩
  intro c₁ c₂ K hc₁ _hcu _hK
  let A : ℝ := max 64 (max (1 / c₁) (max c₂ (max K C)))
  have hA64 : 64 ≤ A := le_max_left _ _
  have hA1 : 1 ≤ A := by linarith
  have hA0 : 0 < A := zero_lt_one.trans_le hA1
  let k : ℝ := (5 / 2 + δ) / δ
  have hk : 0 < k := by dsimp [k]; positivity
  have hAk : 0 < A ^ k := Real.rpow_pos_of_pos hA0 k
  refine ⟨(A ^ k)⁻¹, inv_pos.mpr hAk, ?_⟩
  intro q hprime L P hlines hplanes hLlo hLhi hcover
  let Q := (q : ℝ)
  let n : ℝ := Q ^ ((1 : ℝ) / 2)
  let D : ℝ := Q ^ δ
  have hQ1 : 1 < Q := by
    dsimp only [Q]
    exact_mod_cast hprime.out.one_lt
  have hQ0 : 0 < Q := zero_lt_one.trans hQ1
  have hn : 0 < n := Real.rpow_pos_of_pos hQ0 _
  have hD0 : 0 < D := Real.rpow_pos_of_pos hQ0 _
  have hn2 : n ^ 2 = Q := by
    dsimp only [n]
    rw [rpow_nat_mul Q _ 2 hQ0.le]
    norm_num
  have hn4 : n ^ 4 = Q ^ 2 := by
    rw [show n ^ 4 = (n ^ 2) ^ 2 by ring, hn2]
  have hDn5 : D * n ^ 5 = Q ^ ((5 : ℝ) / 2 + δ) := by
    dsimp only [D, n]
    rw [rpow_nat_mul Q _ 5 hQ0.le, ← Real.rpow_add hQ0]
    congr 1
    norm_num
    ring
  by_cases hAD : A ≤ D
  · have hD1 : 1 ≤ D := hA1.trans hAD
    obtain ⟨hD64, hDc₁, hDc₂, hDK, hDC⟩ :
        64 ≤ D ∧ 1 / c₁ ≤ D ∧ c₂ ≤ D ∧ K ≤ D ∧ C ≤ D := by
      simpa only [A, max_le_iff] using hAD
    have hsize : (Fintype.card (ZMod q) : ℝ) = n ^ 2 := by rw [ZMod.card, hn2]
    have hscale : Scale (ZMod q) n D := by
      refine ⟨hD64, ?_, hsize⟩
      dsimp only [D, n]
      rw [rpow_nat_mul Q _ 80 hQ0.le]
      exact Real.rpow_le_rpow_of_exponent_le hQ1.le (by norm_num; linarith)
    have hlarge : D * n ^ 5 ≤ (P.card : ℝ) := by
      by_contra! hsmall
      have hlo : n ^ 4 / D ≤ (L.card : ℝ) := by
        rw [hn4, div_eq_mul_inv, mul_comm (Q ^ 2) D⁻¹]
        refine (mul_le_mul_of_nonneg_right ?_ (sq_nonneg Q)).trans hLlo
        simpa only [one_div, inv_inv] using inv_anti₀ (one_div_pos.mpr hc₁) hDc₁
      have hhi : (L.card : ℝ) ≤ D * n ^ 4 := by
        rw [hn4]
        exact hLhi.trans (mul_le_mul_of_nonneg_right hDc₂ (sq_nonneg Q))
      obtain ⟨M, hML, hM, hrich⟩ :=
        popular_core n D L P hn hD64 hlo hhi hsmall.le
          (fun l hl => ⟨by rw [line_card l (hlines l hl), hsize], hcover l hl⟩)
      have hcore : Core M n D := by
        refine ⟨fun l hl => hlines l (hML hl), hM, ?_, ?_, hrich⟩
        · exact (Nat.cast_le.mpr (Finset.card_le_card hML)).trans hhi
        · intro π hπ
          calc
            _ ≤ ((L.filter fun l => l ⊆ π).card : ℝ) :=
              Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hML))
            _ ≤ K * Q := hplanes π hπ
            _ ≤ D * n ^ 2 := by rw [hn2]; exact mul_le_mul_of_nonneg_right hDK hQ0.le
      obtain ⟨hplane, htriple⟩ := nonconcentration n D M hscale hcore
      obtain ⟨a, b, s, S, H, ha, hb, hs, hab, hjoins, hchart, htri, hS, hH, hhits⟩ :=
        popular_chart n D M hscale hcore hplane htriple P hsmall.le
          (fun l hl => hcover l (hML hl))
      have enc := projective_encoding a b s S H (n * D ^ 13)
        ha hb hs hab hjoins hchart (by positivity) htri
      obtain ⟨X, Y, hX, hY, hI⟩ := count_encoded hn hD1 hsize hS hH hhits enc
      rw [ZMod.card] at hX hY
      have hIupper : (projIncidences X Y : ℝ) ≤ C * Q ^ ((3 : ℝ) / 2 - η) := by
        simpa only [Real.rpow_one] using hst q X Y
          (by simpa only [Real.rpow_one] using (Nat.cast_le.mpr hX : (X.card : ℝ) ≤ Q))
          (by simpa only [Real.rpow_one] using (Nat.cast_le.mpr hY : (Y.card : ℝ) ≤ Q))
      have hcubes : Q ^ η * Q ^ ((3 : ℝ) / 2 - η) = n ^ 3 := by
        dsimp only [n]
        rw [← Real.rpow_add hQ0, rpow_nat_mul Q _ 3 hQ0.le]
        congr 1
        ring
      have hgain : Q ^ η ≤ C * D ^ 91 := by
        apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hQ0 ((3 : ℝ) / 2 - η))
        calc
          _ = n ^ 3 := hcubes
          _ ≤ (projIncidences X Y : ℝ) * D ^ 91 := (div_le_iff₀ (pow_pos hD0 _)).mp hI
          _ ≤ (C * Q ^ ((3 : ℝ) / 2 - η)) * D ^ 91 :=
            mul_le_mul_of_nonneg_right hIupper (by positivity)
          _ = _ := by ring
      have hloss : C * D ^ 91 ≤ D ^ 92 := by
        rw [show D ^ 92 = D * D ^ 91 by ring]
        exact mul_le_mul_of_nonneg_right hDC (by positivity)
      have hlt : D ^ 92 < Q ^ η := by
        dsimp only [D]
        rw [rpow_nat_mul Q _ 92 hQ0.le]
        exact Real.rpow_lt_rpow_of_exponent_lt hQ1 (by norm_num; linarith)
      exact (not_lt_of_ge (hgain.trans hloss)) hlt
    rw [← hDn5]
    have hc : (A ^ k)⁻¹ ≤ 1 := (inv_le_one₀ hAk).mpr (Real.one_le_rpow hA1 hk.le)
    exact (mul_le_of_le_one_left (by positivity) hc).trans hlarge
  · have hLpos : 0 < (L.card : ℝ) := (mul_pos hc₁ (pow_pos hQ0 _)).trans_le hLlo
    have hLne : L.Nonempty := Finset.card_pos.mp (by exact_mod_cast hLpos)
    obtain ⟨l, hl⟩ := hLne
    have hlne : l.Nonempty := Finset.card_pos.mp (by
      rw [line_card l (hlines l hl), ZMod.card]
      exact hprime.out.pos)
    have hP1 : (1 : ℝ) ≤ P.card := by
      exact_mod_cast Finset.one_le_card.mpr (hlne.mono (hcover l hl))
    have hsmallQ : Q ^ ((5 : ℝ) / 2 + δ) ≤ A ^ k := by
      calc
        _ = D ^ k := by
          dsimp only [D, k]
          rw [← Real.rpow_mul hQ0.le]
          congr 1
          field_simp [hδ.ne']
          ring
        _ ≤ _ := Real.rpow_le_rpow hD0.le (le_of_not_ge hAD) hk.le
    calc
      _ ≤ (A ^ k)⁻¹ * A ^ k := mul_le_mul_of_nonneg_left hsmallQ (inv_nonneg.mpr hAk.le)
      _ = 1 := inv_mul_cancel₀ hAk.ne'
      _ ≤ _ := hP1

end Impl.Applications.WolffAxiom3D
