import BktEstimate.Specs.MainStatement
import Targets.C07D
import BktEstimate.Impl.Applications.Distance.UniformIncidenceWindow

namespace Targets.C07E

open Specs.MainStatement

theorem incidences_in_closed_window :
    ∀ α₁ α₂ : ℝ, 0 < α₁ → α₁ ≤ α₂ → α₂ < 2 →
      ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ 0 < C ∧
        ∀ (q : ℕ) [Fact q.Prime] (N : ℝ)
          (X : Finset (ProjPoint (ZMod q))) (L : Finset (ProjLine (ZMod q))),
          (q : ℝ) ^ α₁ ≤ N → N ≤ (q : ℝ) ^ α₂ →
          (X.card : ℝ) ≤ N → (L.card : ℝ) ≤ N →
          (projIncidences X L : ℝ) ≤ C * N ^ ((3 : ℝ) / 2 - ε) :=
  Impl.Applications.Distance.UniformIncidenceWindow.incidences_in_closed_window

end Targets.C07E
