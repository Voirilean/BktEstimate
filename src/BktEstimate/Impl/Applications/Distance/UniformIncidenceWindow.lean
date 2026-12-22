import BktEstimate.Specs.MainStatement
import BktEstimate.Impl.Incidence.Theorem6_2
import BktEstimate.Impl.Applications.Distance.LocalIncidenceWindow
import Mathlib.Topology.Order.IntermediateValue

namespace Impl.Applications.Distance.UniformIncidenceWindow

open Specs.MainStatement

/-- A fixed pair of constants works at all exponents in the set. -/
private def UniformOn (A : Set ℝ) : Prop :=
  ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ 0 < C ∧
    ∀ α ∈ A, ∀ (q : ℕ) [Fact q.Prime] (N : ℝ)
      (X : Finset (ProjPoint (ZMod q))) (L : Finset (ProjLine (ZMod q))),
      1 ≤ N → (q : ℝ) ^ α = N →
      (X.card : ℝ) ≤ N → (L.card : ℝ) ≤ N →
      (projIncidences X L : ℝ) ≤ C * N ^ ((3 : ℝ) / 2 - ε)

private lemma relax {N ε δ C D : ℝ} (hN : 1 ≤ N) (hδ : δ ≤ ε)
    (hC : 0 < C) (hD : C ≤ D) :
    C * N ^ ((3 : ℝ) / 2 - ε) ≤ D * N ^ ((3 : ℝ) / 2 - δ) :=
  mul_le_mul hD (Real.rpow_le_rpow_of_exponent_le hN (sub_le_sub_left hδ _))
    (Real.rpow_nonneg (zero_le_one.trans hN) _) (hC.le.trans hD)

private lemma uniformOn_Icc {a b : ℝ} (ha : 0 < a) (hb : b < 2) :
    UniformOn (Set.Icc a b) := by
  refine isCompact_Icc.induction_on (p := UniformOn) ?_ ?_ ?_ ?_
  · exact ⟨1 / 2, 1, by norm_num, le_rfl, zero_lt_one, fun _ h => h.elim⟩
  · rintro A B hAB ⟨ε, C, hε, he, hC, h⟩
    exact ⟨ε, C, hε, he, hC, fun α hα => h α (hAB hα)⟩
  · rintro A B ⟨ε, C, hε, he, hC, hA⟩ ⟨δ, D, hδ, _, hD, hB⟩
    refine ⟨min ε δ, max C D, lt_min hε hδ, (min_le_left _ _).trans he,
      hC.trans_le (le_max_left _ _), ?_⟩
    intro α hα q hq N X L hN hqN hX hL
    rcases hα with h | h
    · exact (hA α h q N X L hN hqN hX hL).trans
        (relax hN (min_le_left _ _) hC (le_max_left _ _))
    · exact (hB α h q N X L hN hqN hX hL).trans
        (relax hN (min_le_right _ _) hD (le_max_right _ _))
  · intro α hα
    obtain ⟨s, t, ε, C, _, hs, ht, _, hε, he, hC, h⟩ :=
      Impl.Applications.Distance.LocalIncidenceWindow.incidences_in_local_window
        α (ha.trans_le hα.1) (hα.2.trans_lt hb)
    refine ⟨Set.Ioo s t, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hs ht),
      ε, C, hε, he, hC, ?_⟩
    intro β hβ q hq N X L _ hqN hX hL
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.out.one_lt.le
    exact h q N X L ((Real.rpow_le_rpow_of_exponent_le hq1 hβ.1.le).trans_eq hqN)
      (hqN.ge.trans (Real.rpow_le_rpow_of_exponent_le hq1 hβ.2.le)) hX hL

theorem incidences_in_closed_window :
    ∀ α₁ α₂ : ℝ, 0 < α₁ → α₁ ≤ α₂ → α₂ < 2 →
      ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ 0 < C ∧
        ∀ (q : ℕ) [Fact q.Prime] (N : ℝ)
          (X : Finset (ProjPoint (ZMod q))) (L : Finset (ProjLine (ZMod q))),
          (q : ℝ) ^ α₁ ≤ N → N ≤ (q : ℝ) ^ α₂ →
          (X.card : ℝ) ≤ N → (L.card : ℝ) ≤ N →
          (projIncidences X L : ℝ) ≤ C * N ^ ((3 : ℝ) / 2 - ε) := by
  intro a b ha hab hb
  obtain ⟨ε, C, hε, he, hC, h⟩ := uniformOn_Icc ha hb
  refine ⟨ε, C, hε, he, hC, ?_⟩
  intro q hq N X L hlo hhi hX hL
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.out.one_lt.le
  have hcont : Continuous (fun α : ℝ => (q : ℝ) ^ α) := by
    simp_rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hq1)]
    exact Real.continuous_exp.comp (continuous_const.mul continuous_id)
  obtain ⟨α, hα, hqN⟩ :=
    intermediate_value_Icc hab hcont.continuousOn (show N ∈ Set.Icc _ _ from ⟨hlo, hhi⟩)
  exact h α hα q N X L ((Real.one_le_rpow hq1 ha.le).trans hlo) hqN hX hL

end Impl.Applications.Distance.UniformIncidenceWindow
