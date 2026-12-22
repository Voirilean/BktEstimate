import BktEstimate.Specs.MainStatement
import Targets.C06
import BktEstimate.Impl.Applications.Distance.LocalIncidenceWindow

namespace Targets.C07D

open Specs.MainStatement

theorem incidences_in_local_window :
    ∀ α : ℝ, 0 < α → α < 2 →
      ∃ s t ε C : ℝ, 0 < s ∧ s < α ∧ α < t ∧ t < 2 ∧
        0 < ε ∧ ε ≤ 1 / 2 ∧ 0 < C ∧
        ∀ (q : ℕ) [Fact q.Prime] (N : ℝ)
          (X : Finset (ProjPoint (ZMod q))) (L : Finset (ProjLine (ZMod q))),
          (q : ℝ) ^ s ≤ N → N ≤ (q : ℝ) ^ t →
          (X.card : ℝ) ≤ N → (L.card : ℝ) ≤ N →
          (projIncidences X L : ℝ) ≤ C * N ^ ((3 : ℝ) / 2 - ε) :=
  Impl.Applications.Distance.LocalIncidenceWindow.incidences_in_local_window

end Targets.C07D
