import BktEstimate.Specs.WolffRegulus
import BktEstimate.Impl.Applications.Wolff.Regulus.SkewComplements.Main
import Mathlib.LinearAlgebra.Prod

/-! Adapted coordinates for three skew generators in BKT Lemma 8.2. -/
namespace Impl.Applications.Wolff.Regulus.AdaptedFrame.Main

open Specs.MainStatement Specs.WolffGeometry Specs.WolffRegulus
open Impl.Applications.Wolff.Regulus.SkewComplements.Main (line_lift skew_complements)

variable {F : Type} [Field F]

/-- A vector in the intersection has zero parameter in the second summand. -/
private theorem zero_parameter {f h : Row2 F →ₗ[F] Hom4 F}
    (hfh : Function.Bijective (fun p : Block2 F => f p.1 + h p.2))
    {u v : Row2 F} (he : f u = h v) : v = 0 := by
  have e : ((0, v) : Block2 F) = (u, 0) := hfh.injective (by simp [he])
  exact congrArg Prod.snd e

theorem adapted_frame [Fintype F] [DecidableEq F] (a b c : Line F)
    (ha : IsLine3 a) (hb : IsLine3 b) (hc : IsLine3 c)
    (hab : Skew a b) (hac : Skew a c) (hbc : Skew b c) :
    ∃ E : RegulusFrame F, Adapted E a b c := by
  obtain ⟨f, hf⟩ := line_lift a ha
  obtain ⟨g, hg⟩ := line_lift b hb
  obtain ⟨h, hh⟩ := line_lift c hc
  have fg := skew_complements a b ha hb hab f g hf hg
  have fh := skew_complements a c ha hc hac f h hf hh
  have gh := skew_complements b c hb hc hbc g h hg hh
  let T : Block2 F ≃ₗ[F] Hom4 F := LinearEquiv.ofBijective (f.coprod g) fg
  let P := T.symm
  let X : Row2 F →ₗ[F] Row2 F :=
    (LinearMap.fst F _ _).comp (P.toLinearMap.comp h)
  let Y : Row2 F →ₗ[F] Row2 F :=
    (LinearMap.snd F _ _).comp (P.toLinearMap.comp h)
  have decomp (u : Row2 F) : f (X u) + g (Y u) = h u := T.apply_symm_apply (h u)
  have injX : Function.Injective X := by
    intro u v huv
    apply sub_eq_zero.mp
    have he := decomp (u - v)
    rw [map_sub X, huv, sub_self, map_zero, zero_add] at he
    exact zero_parameter gh he
  have injY : Function.Injective Y := by
    intro u v huv
    apply sub_eq_zero.mp
    have he := decomp (u - v)
    rw [map_sub Y, huv, sub_self, map_zero, add_zero] at he
    exact zero_parameter fh he
  let A := LinearEquiv.ofBijective X (⟨injX, Finite.surjective_of_injective injX⟩)
  let B := LinearEquiv.ofBijective Y (⟨injY, Finite.surjective_of_injective injY⟩)
  let Q : Block2 F ≃ₗ[F] Block2 F :=
    { toFun := fun p => (A.symm p.1, B.symm p.2)
      invFun := fun p => (A p.1, B p.2)
      left_inv := by intro p; simp
      right_inv := by intro p; simp
      map_add' := by intro p q; simp
      map_smul' := by intro t p; simp }
  refine ⟨P.trans Q, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨u, hu⟩ := hf x hx
    have e : P (x, 1) = (u, 0) := by
      apply T.injective
      unfold P
      rw [T.apply_symm_apply]
      change (x, 1) = f u + g 0
      rw [hu, map_zero, add_zero]
    change B.symm (P (x, 1)).2 = 0
    rw [e]
    exact map_zero B.symm
  · intro x hx
    obtain ⟨u, hu⟩ := hg x hx
    have e : P (x, 1) = (0, u) := by
      apply T.injective
      unfold P
      rw [T.apply_symm_apply]
      change (x, 1) = f 0 + g u
      rw [hu, map_zero, zero_add]
    change A.symm (P (x, 1)).1 = 0
    rw [e]
    exact map_zero A.symm
  · intro x hx
    obtain ⟨u, hu⟩ := hh x hx
    rw [← hu]
    change A.symm (A u) = B.symm (B u)
    rw [A.symm_apply_apply, B.symm_apply_apply]

end Impl.Applications.Wolff.Regulus.AdaptedFrame.Main
