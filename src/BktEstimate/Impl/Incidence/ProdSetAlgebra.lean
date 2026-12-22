import BktEstimate.Specs.MainStatement
import BktEstimate.Specs.CombinatoricsHelpers

/-!
# Product-set algebra helpers

This module collects the elementary algebraic identities about the product set
`prodset A B = {a * b | a ∈ A, b ∈ B}` and the iterated product sets used by the
multiplicative Balog--Szemerédi--Gowers and Plünnecke steps of card `C06A4`.

Card C06A4A uses three identities.

* `mem_prodset` unfolds membership of a product set;
* `prodset_image_mul` identifies the product set of two dilates `c·A`, `c·B`
  with the `c²`-dilate of `prodset A B` (no injectivity of the dilation is
  needed, since the identity holds pointwise for the witnesses);
* `iterProd_two_prodset` says that `iterProd B 2` together with the inverse of
  `iterProd B 0 = {1}` recovers `prodset B B`.
-/

namespace Impl.Incidence.ProdSetAlgebra

open Classical

/-- Membership in a product set: `z ∈ A·B` iff `z = a*b` for some `a ∈ A`,
`b ∈ B`. -/
theorem mem_prodset :
    ∀ {α : Type*} [Mul α] [DecidableEq α] {A B : Finset α} {z : α},
      z ∈ Specs.MainStatement.prodset A B ↔ ∃ a ∈ A, ∃ b ∈ B, z = a * b := by
  intro α instMul instDecEq A B z
  constructor
  · intro hz
    rw [Specs.MainStatement.prodset] at hz
    rcases Finset.mem_image.mp hz with ⟨p, hp, hpz⟩
    rcases Finset.mem_product.mp hp with ⟨hpa, hpb⟩
    exact ⟨p.1, hpa, p.2, hpb, hpz.symm⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    rw [Specs.MainStatement.prodset]
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩

/-- Multiplying on the right by the singleton `{1}` leaves a finset of a
monoid unchanged. -/
lemma prodset_singleton_right {α : Type*} [Monoid α] [DecidableEq α]
    (B : Finset α) : Specs.MainStatement.prodset B ({1} : Finset α) = B := by
  ext z
  rw [mem_prodset]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    simpa [Finset.mem_singleton.mp hb] using ha
  · intro hz
    exact ⟨z, hz, 1, Finset.mem_singleton_self 1, by simp⟩

/-- Multiplying on the left by the singleton `{1}` leaves a finset of a
monoid unchanged. -/
lemma prodset_singleton_left {α : Type*} [Monoid α] [DecidableEq α]
    (B : Finset α) : Specs.MainStatement.prodset ({1} : Finset α) B = B := by
  ext z
  rw [mem_prodset]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    simpa [Finset.mem_singleton.mp ha] using hb
  · intro hz
    exact ⟨1, Finset.mem_singleton_self 1, z, hz, by simp⟩

/-- The product set of two dilated finsets is the `c²`-dilate of the original
product set: `(cA)·(cB) = c²·(A·B)`.  This uses only commutativity of
multiplication and requires no injectivity of `x ↦ c*x`. -/
theorem prodset_image_mul :
    ∀ {F : Type*} [CommSemiring F] [DecidableEq F] (c : F) (A B : Finset F),
      Specs.MainStatement.prodset (A.image fun x => c * x) (B.image fun x => c * x) =
        (Specs.MainStatement.prodset A B).image fun x => c ^ 2 * x := by
  intro F instCommSemiring instDecEq c A B
  ext z
  constructor
  · intro hz
    rw [Specs.MainStatement.prodset] at hz
    rcases Finset.mem_image.mp hz with ⟨p, hp, hpz⟩
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rcases p with ⟨x, y⟩
    simp only at hp1 hp2 hpz
    rcases Finset.mem_image.mp hp1 with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨b, hb, rfl⟩
    rw [← hpz]
    apply Finset.mem_image.mpr
    refine ⟨a * b, ?_, ?_⟩
    · rw [Specs.MainStatement.prodset]
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
    · ring
  · intro hz
    rcases Finset.mem_image.mp hz with ⟨w, hw, hwz⟩
    rw [Specs.MainStatement.prodset] at hw
    rcases Finset.mem_image.mp hw with ⟨p, hp, hpw⟩
    rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
    rw [← hwz]
    rw [Specs.MainStatement.prodset]
    apply Finset.mem_image.mpr
    refine ⟨(c * p.1, c * p.2), ?_, ?_⟩
    · exact Finset.mem_product.mpr
        ⟨Finset.mem_image.mpr ⟨p.1, ha, rfl⟩,
         Finset.mem_image.mpr ⟨p.2, hb, rfl⟩⟩
    · simp only
      rw [← hpw]
      ring

/-- `prodset (iterProd B 2) (inv (iterProd B 0)) = prodset B B`.  Since
`iterProd B 0 = {1}` and its inverse image is again `{1}`, while
`iterProd B 1 = {1}·B = B`, the statement reduces to `prodset (B·B) {1} = B·B`. -/
theorem iterProd_two_prodset :
    ∀ {α : Type*} [CommGroup α] [DecidableEq α] (B : Finset α),
      Specs.MainStatement.prodset (Specs.CombinatoricsHelpers.iterProd B 2)
        ((Specs.CombinatoricsHelpers.iterProd B 0).image fun x => x⁻¹) =
        Specs.MainStatement.prodset B B := by
  intro α instCommGroup instDecEq B
  have h1 : Specs.CombinatoricsHelpers.iterProd B 1 = B := by
    change Specs.MainStatement.prodset ({1} : Finset α) B = B
    exact prodset_singleton_left B
  have h2 : Specs.CombinatoricsHelpers.iterProd B 2 = Specs.MainStatement.prodset B B := by
    change Specs.MainStatement.prodset (Specs.CombinatoricsHelpers.iterProd B 1) B =
      Specs.MainStatement.prodset B B
    rw [h1]
  have h0 : (Specs.CombinatoricsHelpers.iterProd B 0).image (fun x : α => x⁻¹) =
      ({1} : Finset α) := by
    change ({1} : Finset α).image (fun x : α => x⁻¹) = ({1} : Finset α)
    simp
  rw [h2, h0]
  exact prodset_singleton_right (Specs.MainStatement.prodset B B)

end Impl.Incidence.ProdSetAlgebra
