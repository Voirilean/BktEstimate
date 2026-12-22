import BktEstimate.Specs.MainStatement
import BktEstimate.Specs.CombinatoricsHelpers
import BktEstimate.Impl.Incidence.ProdSetAlgebra

namespace Targets.C06A4A

theorem mem_prodset :
    ∀ {α : Type*} [Mul α] [DecidableEq α] {A B : Finset α} {z : α},
      z ∈ Specs.MainStatement.prodset A B ↔ ∃ a ∈ A, ∃ b ∈ B, z = a * b :=
  Impl.Incidence.ProdSetAlgebra.mem_prodset

theorem prodset_image_mul :
    ∀ {F : Type*} [CommSemiring F] [DecidableEq F] (c : F) (A B : Finset F),
      Specs.MainStatement.prodset (A.image fun x => c * x) (B.image fun x => c * x) =
        (Specs.MainStatement.prodset A B).image fun x => c ^ 2 * x :=
  Impl.Incidence.ProdSetAlgebra.prodset_image_mul

theorem iterProd_two_prodset :
    ∀ {α : Type*} [CommGroup α] [DecidableEq α] (B : Finset α),
      Specs.MainStatement.prodset (Specs.CombinatoricsHelpers.iterProd B 2)
        ((Specs.CombinatoricsHelpers.iterProd B 0).image fun x => x⁻¹) =
        Specs.MainStatement.prodset B B :=
  Impl.Incidence.ProdSetAlgebra.iterProd_two_prodset

end Targets.C06A4A
