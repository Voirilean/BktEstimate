import BktEstimate.Specs.MainStatement
import BktEstimate.Specs.CombinatoricsHelpers
import BktEstimate.Impl.Combinatorics.SumsetFoundations
import BktEstimate.Impl.SumProduct.PolynomialEstimate
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

namespace Impl.SumProduct.Theorem4_3

open scoped BigOperators Pointwise

/-! ## Basic Finset / Sumset / Prodset Bridges -/

private lemma sumset_eq_add {α : Type*} [Add α] [DecidableEq α] (A B : Finset α) :
    Specs.MainStatement.sumset A B = A + B := by
  ext x
  simp only [Specs.MainStatement.sumset, Finset.mem_image, Finset.mem_product, Finset.mem_add]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩

private lemma prodset_eq_mul {α : Type*} [Mul α] [DecidableEq α] (A B : Finset α) :
    Specs.MainStatement.prodset A B = A * B := by
  ext x
  simp only [Specs.MainStatement.prodset, Finset.mem_image, Finset.mem_product, Finset.mem_mul]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩

private lemma sumset_neg_eq_sub {α : Type*} [AddGroup α] [DecidableEq α] (A B : Finset α) :
    Specs.MainStatement.sumset A (B.image (-·)) = A - B := by
  rw [sumset_eq_add]
  ext x
  simp only [Finset.mem_add, Finset.mem_image, Finset.mem_sub]
  constructor
  · rintro ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a, ha, b, hb, sub_eq_add_neg a b⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, -b, ⟨b, hb, rfl⟩, (sub_eq_add_neg a b).symm⟩

private lemma card_image_mul_left {F : Type*} [Field F] [DecidableEq F]
    (A : Finset F) {c : F} (hc : c ≠ 0) :
    (A.image (c * ·)).card = A.card :=
  Finset.card_image_of_injective A (mul_right_injective₀ hc)

private lemma sumset_image_mul_left {F : Type*} [Field F] [DecidableEq F]
    (A B : Finset F) (c : F) :
    Specs.MainStatement.sumset (A.image (c * ·)) (B.image (c * ·)) =
      (Specs.MainStatement.sumset A B).image (c * ·) := by
  ext x
  simp only [Specs.MainStatement.sumset, Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, rfl⟩
    exact ⟨a + b, ⟨(a, b), ⟨ha, hb⟩, rfl⟩, by ring⟩
  · rintro ⟨s, ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩, rfl⟩
    exact ⟨(c * a, c * b), ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, by ring⟩

private lemma prodset_image_mul_left {F : Type*} [Field F] [DecidableEq F]
    (A B : Finset F) (c : F) :
    Specs.MainStatement.prodset (A.image (c * ·)) (B.image (c * ·)) =
      (Specs.MainStatement.prodset A B).image ((c * c) * ·) := by
  ext x
  simp only [Specs.MainStatement.prodset, Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, rfl⟩
    exact ⟨a * b, ⟨(a, b), ⟨ha, hb⟩, rfl⟩, by ring⟩
  · rintro ⟨p, ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩, rfl⟩
    exact ⟨(c * a, c * b), ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, by ring⟩

/-! ## Subfield Construction from Closed Finite Subset -/

private def subfieldOfClosed {F : Type*} [Field F]
    (B : Finset F) (h0 : (0 : F) ∈ B) (h1 : (1 : F) ∈ B)
    (hadd : ∀ a ∈ B, ∀ b ∈ B, a + b ∈ B)
    (hmul : ∀ a ∈ B, ∀ b ∈ B, a * b ∈ B) : Subfield F where
  carrier := (B : Set F)
  zero_mem' := h0
  one_mem' := h1
  add_mem' ha hb := hadd _ ha _ hb
  mul_mem' ha hb := hmul _ ha _ hb
  neg_mem' {a} ha := by
    classical
    have hsub : B.image (a + ·) ⊆ B := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
      exact hadd a ha b hb
    have hcard : B.card ≤ (B.image (a + ·)).card := by
      rw [Finset.card_image_of_injective B (add_right_injective a)]
    have heq : B.image (a + ·) = B := Finset.eq_of_subset_of_card_le hsub hcard
    have h0mem : (0 : F) ∈ B.image (a + ·) := heq.symm ▸ h0
    rcases Finset.mem_image.mp h0mem with ⟨b, hb, hab⟩
    have hneg : -a = b := neg_eq_of_add_eq_zero_right hab
    rw [hneg]
    exact hb
  inv_mem' {a} ha := by
    classical
    by_cases ha0 : a = 0
    · simpa [ha0] using h0
    · have hsub : B.image (a * ·) ⊆ B := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
        exact hmul a ha b hb
      have hcard : B.card ≤ (B.image (a * ·)).card := by
        rw [Finset.card_image_of_injective B (mul_right_injective₀ ha0)]
      have heq : B.image (a * ·) = B := Finset.eq_of_subset_of_card_le hsub hcard
      have h1mem : (1 : F) ∈ B.image (a * ·) := heq.symm ▸ h1
      rcases Finset.mem_image.mp h1mem with ⟨b, hb, hab⟩
      have hinv : a⁻¹ = b := inv_eq_of_mul_eq_one_right hab
      rw [hinv]
      exact hb

private lemma nat_card_subfieldOfClosed {F : Type*} [Field F] [Fintype F]
    (B : Finset F) (h0 : (0 : F) ∈ B) (h1 : (1 : F) ∈ B)
    (hadd : ∀ a ∈ B, ∀ b ∈ B, a + b ∈ B)
    (hmul : ∀ a ∈ B, ∀ b ∈ B, a * b ∈ B) :
    Nat.card (subfieldOfClosed B h0 h1 hadd hmul) = B.card := by
  have heq : (subfieldOfClosed B h0 h1 hadd hmul : Type _) ≃ B := Equiv.refl _
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma nat_card_subfield_top {F : Type*} [Field F] [Fintype F] :
    Nat.card (⊤ : Subfield F) = Fintype.card F := by
  have heq : ((⊤ : Subfield F) : Type _) ≃ F :=
    ⟨fun x => x.1, fun x => ⟨x, trivial⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card]

/-! ## PolyExpr Combinators -/

open Specs.CombinatoricsHelpers in
private def liftLeft {n : ℕ} (m : ℕ) : PolyExpr n → PolyExpr (n + m)
  | .var i => .var (Fin.castAdd m i)
  | .zero => .zero
  | .one => .one
  | .add p q => .add (liftLeft m p) (liftLeft m q)
  | .sub p q => .sub (liftLeft m p) (liftLeft m q)
  | .mul p q => .mul (liftLeft m p) (liftLeft m q)

open Specs.CombinatoricsHelpers in
private def liftRight (n : ℕ) {m : ℕ} : PolyExpr m → PolyExpr (n + m)
  | .var i => .var (Fin.natAdd n i)
  | .zero => .zero
  | .one => .one
  | .add p q => .add (liftRight n p) (liftRight n q)
  | .sub p q => .sub (liftRight n p) (liftRight n q)
  | .mul p q => .mul (liftRight n p) (liftRight n q)

private def concatVec {α : Type*} {n m : ℕ} (u : Fin n → α) (v : Fin m → α) : Fin (n + m) → α :=
  fun i => if h : i.1 < n then u ⟨i.1, h⟩ else v ⟨i.1 - n, by omega⟩

private lemma concatVec_castAdd {α : Type*} {n m : ℕ} (u : Fin n → α) (v : Fin m → α)
    (i : Fin n) : concatVec u v (Fin.castAdd m i) = u i := by
  simp [concatVec, i.isLt]

private lemma concatVec_natAdd {α : Type*} {n m : ℕ} (u : Fin n → α) (v : Fin m → α)
    (j : Fin m) : concatVec u v (Fin.natAdd n j) = v j := by
  have h : ¬ (n + j.1 < n) := by omega
  simp [concatVec, h]

open Specs.CombinatoricsHelpers in
private lemma evalPoly_liftLeft {n m : ℕ} {F : Type*} [Ring F]
    (x : Fin (n + m) → F) (p : PolyExpr n) :
    evalPoly x (liftLeft m p) = evalPoly (fun i => x (Fin.castAdd m i)) p := by
  induction p with
  | var i => rfl
  | zero => rfl
  | one => rfl
  | add p q hp hq => simp [liftLeft, evalPoly, hp, hq]
  | sub p q hp hq => simp [liftLeft, evalPoly, hp, hq]
  | mul p q hp hq => simp [liftLeft, evalPoly, hp, hq]

open Specs.CombinatoricsHelpers in
private lemma evalPoly_liftRight {n m : ℕ} {F : Type*} [Ring F]
    (x : Fin (n + m) → F) (p : PolyExpr m) :
    evalPoly x (liftRight n p) = evalPoly (fun i => x (Fin.natAdd n i)) p := by
  induction p with
  | var i => rfl
  | zero => rfl
  | one => rfl
  | add p q hp hq => simp [liftRight, evalPoly, hp, hq]
  | sub p q hp hq => simp [liftRight, evalPoly, hp, hq]
  | mul p q hp hq => simp [liftRight, evalPoly, hp, hq]

open Specs.CombinatoricsHelpers in
private lemma mem_evalPolySet {n : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (A : Finset F) (p : PolyExpr n) (y : F) :
    y ∈ evalPolySet F A p ↔ ∃ v : Fin n → F, (∀ i, v i ∈ A) ∧ evalPoly v p = y := by
  classical
  simp only [evalPolySet, Finset.mem_image, Fintype.mem_piFinset]

open Specs.CombinatoricsHelpers in
private lemma evalPolySet_var0 {F : Type*} [Field F] [DecidableEq F] (A : Finset F) :
    evalPolySet F A (PolyExpr.var (0 : Fin 1)) = A := by
  ext y
  rw [mem_evalPolySet]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact hv 0
  · intro hy
    exact ⟨fun _ => y, fun _ => hy, rfl⟩

open Specs.CombinatoricsHelpers in
private def polyAdd {n m : ℕ} (p : PolyExpr n) (q : PolyExpr m) : PolyExpr (n + m) :=
  .add (liftLeft m p) (liftRight n q)

open Specs.CombinatoricsHelpers in
private def polySub {n m : ℕ} (p : PolyExpr n) (q : PolyExpr m) : PolyExpr (n + m) :=
  .sub (liftLeft m p) (liftRight n q)

open Specs.CombinatoricsHelpers in
private def polyMul {n m : ℕ} (p : PolyExpr n) (q : PolyExpr m) : PolyExpr (n + m) :=
  .mul (liftLeft m p) (liftRight n q)

open Specs.CombinatoricsHelpers in
private def polyStep {n : ℕ} (p : PolyExpr n) : PolyExpr ((n + (n + n)) + (n + (n + n))) :=
  polyAdd (polyMul p (polySub p p)) (polyMul p (polySub p p))

open Specs.CombinatoricsHelpers in
private lemma evalPolySet_polyAdd {n m : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (A : Finset F) (p : PolyExpr n) (q : PolyExpr m) :
    evalPolySet F A (polyAdd p q) = evalPolySet F A p + evalPolySet F A q := by
  ext y
  rw [mem_evalPolySet, Finset.mem_add]
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨evalPoly (fun i => v (Fin.castAdd m i)) p, ?_,
            evalPoly (fun j => v (Fin.natAdd n j)) q, ?_, ?_⟩
    · rw [mem_evalPolySet]; exact ⟨_, fun i => hv _, rfl⟩
    · rw [mem_evalPolySet]; exact ⟨_, fun j => hv _, rfl⟩
    · simp [polyAdd, evalPoly, evalPoly_liftLeft, evalPoly_liftRight]
  · rintro ⟨a, ha, b, hb, rfl⟩
    rw [mem_evalPolySet] at ha hb
    rcases ha with ⟨u, hu, rfl⟩
    rcases hb with ⟨v, hv, rfl⟩
    refine ⟨concatVec u v, ?_, ?_⟩
    · intro k
      by_cases hk : k.1 < n
      · simp [concatVec, hk, hu]
      · simp [concatVec, hk, hv]
    · simp only [polyAdd, evalPoly, evalPoly_liftLeft, evalPoly_liftRight]
      congr 1
      · congr 1; funext i; exact concatVec_castAdd u v i
      · congr 1; funext j; exact concatVec_natAdd u v j

open Specs.CombinatoricsHelpers in
private lemma evalPolySet_polySub {n m : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (A : Finset F) (p : PolyExpr n) (q : PolyExpr m) :
    evalPolySet F A (polySub p q) = evalPolySet F A p - evalPolySet F A q := by
  ext y
  rw [mem_evalPolySet, Finset.mem_sub]
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨evalPoly (fun i => v (Fin.castAdd m i)) p, ?_,
            evalPoly (fun j => v (Fin.natAdd n j)) q, ?_, ?_⟩
    · rw [mem_evalPolySet]; exact ⟨_, fun i => hv _, rfl⟩
    · rw [mem_evalPolySet]; exact ⟨_, fun j => hv _, rfl⟩
    · simp [polySub, evalPoly, evalPoly_liftLeft, evalPoly_liftRight]
  · rintro ⟨a, ha, b, hb, rfl⟩
    rw [mem_evalPolySet] at ha hb
    rcases ha with ⟨u, hu, rfl⟩
    rcases hb with ⟨v, hv, rfl⟩
    refine ⟨concatVec u v, ?_, ?_⟩
    · intro k
      by_cases hk : k.1 < n
      · simp [concatVec, hk, hu]
      · simp [concatVec, hk, hv]
    · simp only [polySub, evalPoly, evalPoly_liftLeft, evalPoly_liftRight]
      congr 1
      · congr 1; funext i; exact concatVec_castAdd u v i
      · congr 1; funext j; exact concatVec_natAdd u v j

open Specs.CombinatoricsHelpers in
private lemma evalPolySet_polyMul {n m : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (A : Finset F) (p : PolyExpr n) (q : PolyExpr m) :
    evalPolySet F A (polyMul p q) = evalPolySet F A p * evalPolySet F A q := by
  ext y
  rw [mem_evalPolySet, Finset.mem_mul]
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨evalPoly (fun i => v (Fin.castAdd m i)) p, ?_,
            evalPoly (fun j => v (Fin.natAdd n j)) q, ?_, ?_⟩
    · rw [mem_evalPolySet]; exact ⟨_, fun i => hv _, rfl⟩
    · rw [mem_evalPolySet]; exact ⟨_, fun j => hv _, rfl⟩
    · simp [polyMul, evalPoly, evalPoly_liftLeft, evalPoly_liftRight]
  · rintro ⟨a, ha, b, hb, rfl⟩
    rw [mem_evalPolySet] at ha hb
    rcases ha with ⟨u, hu, rfl⟩
    rcases hb with ⟨v, hv, rfl⟩
    refine ⟨concatVec u v, ?_, ?_⟩
    · intro k
      by_cases hk : k.1 < n
      · simp [concatVec, hk, hu]
      · simp [concatVec, hk, hv]
    · simp only [polyMul, evalPoly, evalPoly_liftLeft, evalPoly_liftRight]
      congr 1
      · congr 1; funext i; exact concatVec_castAdd u v i
      · congr 1; funext j; exact concatVec_natAdd u v j

open Specs.CombinatoricsHelpers in
private lemma evalPolySet_polyStep {n : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (A : Finset F) (p : PolyExpr n) :
    let B := evalPolySet F A p
    evalPolySet F A (polyStep p) = B * (B - B) + B * (B - B) := by
  dsimp only [polyStep]
  rw [evalPolySet_polyAdd, evalPolySet_polyMul, evalPolySet_polySub]

private lemma subset_step_of_zero_one {F : Type*} [Field F] [DecidableEq F]
    {B : Finset F} (h0 : (0 : F) ∈ B) (h1 : (1 : F) ∈ B) :
    B ⊆ B * (B - B) + B * (B - B) := by
  intro b hb
  have h10 : (1 : F) - 0 ∈ B - B := Finset.sub_mem_sub h1 h0
  have h00 : (0 : F) - 0 ∈ B - B := Finset.sub_mem_sub h0 h0
  have hleft : b * ((1 : F) - 0) ∈ B * (B - B) := Finset.mul_mem_mul hb h10
  have hright : (0 : F) * ((0 : F) - 0) ∈ B * (B - B) := Finset.mul_mem_mul h0 h00
  have hsum : b * ((1 : F) - 0) + (0 : F) * ((0 : F) - 0) ∈ B * (B - B) + B * (B - B) :=
    Finset.add_mem_add hleft hright
  simpa using hsum

/-! ## Part 2: Dilation + L^2 Boost to Linear Surjection -/

private def linImg {F : Type*} [Field F] [DecidableEq F]
    {m : ℕ} (A' : Finset F) (c : Fin m → F) : Finset F := by
  classical
  exact (Fintype.piFinset (fun _ : Fin m => A')).image (fun v => ∑ i, c i * v i)

private lemma mem_linImg {F : Type*} [Field F] [DecidableEq F]
    {m : ℕ} (A' : Finset F) (c : Fin m → F) (x : F) :
    x ∈ linImg A' c ↔ ∃ v : Fin m → F, (∀ i, v i ∈ A') ∧ (∑ i, c i * v i) = x := by
  classical
  simp only [linImg, Finset.mem_image, Fintype.mem_piFinset]

private lemma linImg_one {F : Type*} [Field F] [DecidableEq F] (A' : Finset F) :
    linImg A' (fun _ : Fin 1 => (1 : F)) = A' := by
  ext x
  rw [mem_linImg]
  constructor
  · rintro ⟨v, hv, rfl⟩; simpa using hv 0
  · intro hx; exact ⟨fun _ => x, fun _ => hx, by simp⟩

private lemma linImg_snoc {F : Type*} [Field F] [DecidableEq F]
    {m : ℕ} (A' : Finset F) (c : Fin m → F) (ξ : F) :
    linImg A' (@Fin.snoc m (fun _ => F) c ξ) =
      Specs.MainStatement.sumset (linImg A' c) (A'.image (ξ * ·)) := by
  ext x
  rw [mem_linImg]
  simp only [Specs.MainStatement.sumset, Finset.mem_image, Finset.mem_product, mem_linImg]
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨(∑ i : Fin m, c i * v i.castSucc, ξ * v (Fin.last m)), ⟨?_, ?_⟩, ?_⟩
    · exact ⟨fun i => v i.castSucc, fun i => hv _, rfl⟩
    · exact ⟨v (Fin.last m), hv _, rfl⟩
    · dsimp only
      rw [Fin.sum_univ_castSucc]
      simp [Fin.snoc]
  · rintro ⟨⟨s, t⟩, ⟨⟨u, hu, rfl⟩, ⟨a, ha, rfl⟩⟩, rfl⟩
    refine ⟨@Fin.snoc m (fun _ => F) u a, ?_, ?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last => simpa using ha
      | cast j => simpa using hu j
    · dsimp only
      rw [Fin.sum_univ_castSucc]
      simp [Fin.snoc]

private lemma linImg_add_self {F : Type*} [Field F] [DecidableEq F]
    {m : ℕ} (A' : Finset F) (c : Fin m → F) :
    Specs.MainStatement.sumset (linImg A' c) (linImg A' c) =
      linImg A' (concatVec c c) := by
  ext x
  simp only [Specs.MainStatement.sumset, Finset.mem_image, Finset.mem_product, mem_linImg]
  constructor
  · rintro ⟨⟨y, z⟩, ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩, rfl⟩
    refine ⟨concatVec u v, ?_, ?_⟩
    · intro i
      by_cases hi : i.1 < m
      · simp [concatVec, hi, hu]
      · simp [concatVec, hi, hv]
    · dsimp only
      rw [Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [concatVec_castAdd, concatVec_castAdd]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [concatVec_natAdd, concatVec_natAdd]
  · rintro ⟨w, hw, rfl⟩
    refine ⟨(∑ i : Fin m, c i * w (Fin.castAdd m i),
             ∑ j : Fin m, c j * w (Fin.natAdd m j)), ⟨?_, ?_⟩, ?_⟩
    · exact ⟨fun i => w (Fin.castAdd m i), fun i => hw _, rfl⟩
    · exact ⟨fun j => w (Fin.natAdd m j), fun j => hw _, rfl⟩
    · dsimp only
      rw [Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [concatVec_castAdd]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [concatVec_natAdd]

private lemma dilation_iter {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (A' : Finset F) (δ : ℝ)
    (h0 : (0 : F) ∈ A')
    (hA'_size : (Fintype.card F : ℝ) ^ (δ / 2) ≤ (A'.card : ℝ))
    (hF_quarter : (2 : ℝ) ≤ (Fintype.card F : ℝ) ^ (δ / 4)) :
    ∀ j : ℕ, ∃ c : Fin (j + 1) → F,
      (Fintype.card F : ℝ) / 10 ≤ ((linImg A' c).card : ℝ) ∨
      (Fintype.card F : ℝ) ^ (δ / 2 + (j : ℝ) * (δ / 4)) ≤ ((linImg A' c).card : ℝ) := by
  intro j
  induction j with
  | zero =>
    refine ⟨fun _ => 1, Or.inr ?_⟩
    rw [linImg_one]
    simpa using hA'_size
  | succ j ih =>
    rcases ih with ⟨c, hT⟩
    set T := linImg A' c
    have hT_ne : T.Nonempty := by
      refine ⟨0, (mem_linImg A' c 0).mpr ⟨fun _ => 0, fun _ => h0, by simp⟩⟩
    have hA'_ne : A'.Nonempty := ⟨0, h0⟩
    rcases hT with hT_big | hT_pow
    · refine ⟨@Fin.snoc (j + 1) (fun _ => F) c 1, Or.inl ?_⟩
      rw [linImg_snoc]
      have hsub : T ⊆ Specs.MainStatement.sumset T (A'.image ((1 : F) * ·)) := by
        intro t ht
        rw [Specs.MainStatement.sumset, Finset.mem_image]
        exact ⟨(t, 0), Finset.mem_product.mpr ⟨ht, Finset.mem_image.mpr ⟨0, h0, by simp⟩⟩,
          by simp⟩
      exact hT_big.trans (Nat.cast_le.mpr (Finset.card_le_card hsub))
    · obtain ⟨ξ, _, hξ_bound⟩ :=
        Impl.Combinatorics.SumsetFoundations.dilation_sumset_lower_bound T A' hT_ne hA'_ne
      refine ⟨@Fin.snoc (j + 1) (fun _ => F) c ξ, ?_⟩
      rw [linImg_snoc]
      rcases le_total ((Fintype.card F : ℝ) / 10) ((T.card : ℝ) * (A'.card : ℝ) / 2) with hmin | hmin
      · left
        have hmin_eq : min ((T.card : ℝ) * (A'.card : ℝ) / 2) ((Fintype.card F : ℝ) / 10) =
            (Fintype.card F : ℝ) / 10 := min_eq_right hmin
        rw [hmin_eq] at hξ_bound
        exact hξ_bound
      · right
        have hmin_eq : min ((T.card : ℝ) * (A'.card : ℝ) / 2) ((Fintype.card F : ℝ) / 10) =
            (T.card : ℝ) * (A'.card : ℝ) / 2 := min_eq_left hmin
        rw [hmin_eq] at hξ_bound
        have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
        have hhalf : (Fintype.card F : ℝ) ^ (δ / 2) =
            (Fintype.card F : ℝ) ^ (δ / 4) * (Fintype.card F : ℝ) ^ (δ / 4) := by
          rw [← Real.rpow_add hq_pos]
          ring_nf
        have hA'_half : (Fintype.card F : ℝ) ^ (δ / 4) ≤ (A'.card : ℝ) / 2 := by
          have h1 : (Fintype.card F : ℝ) ^ (δ / 4) * 2 ≤ (A'.card : ℝ) := by
            calc (Fintype.card F : ℝ) ^ (δ / 4) * 2
                ≤ (Fintype.card F : ℝ) ^ (δ / 4) * (Fintype.card F : ℝ) ^ (δ / 4) := by
                  gcongr
              _ = (Fintype.card F : ℝ) ^ (δ / 2) := hhalf.symm
              _ ≤ (A'.card : ℝ) := hA'_size
          linarith
        have hpow_step : (Fintype.card F : ℝ) ^ (δ / 2 + ((j + 1 : ℕ) : ℝ) * (δ / 4)) =
            (Fintype.card F : ℝ) ^ (δ / 2 + (j : ℝ) * (δ / 4)) * (Fintype.card F : ℝ) ^ (δ / 4) := by
          rw [← Real.rpow_add hq_pos]
          congr 1
          push_cast
          ring
        rw [hpow_step]
        calc (Fintype.card F : ℝ) ^ (δ / 2 + (j : ℝ) * (δ / 4)) * (Fintype.card F : ℝ) ^ (δ / 4)
            ≤ (T.card : ℝ) * ((A'.card : ℝ) / 2) := by gcongr
          _ = (T.card : ℝ) * (A'.card : ℝ) / 2 := by ring
          _ ≤ ((Specs.MainStatement.sumset T (A'.image (ξ * ·))).card : ℝ) := hξ_bound

private def HasLinSurj {F : Type*} [Field F] (B : Finset F) (k : ℕ) : Prop :=
  ∃ c : Fin k → F, ∀ x : F, ∃ v : Fin k → F, (∀ i, v i ∈ B) ∧ (∑ i, c i * v i) = x

private lemma build_linear_surjection {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (A' : Finset F) (δ : ℝ) (hδ0 : 0 < δ)
    (h0 : (0 : F) ∈ A')
    (hA'_size : (Fintype.card F : ℝ) ^ (δ / 2) ≤ (A'.card : ℝ))
    (hA'_30 : 30 ≤ A'.card)
    (hF_quarter : (2 : ℝ) ≤ (Fintype.card F : ℝ) ^ (δ / 4)) :
    HasLinSurj A' ((Nat.ceil (4 / δ) + 2) + (Nat.ceil (4 / δ) + 2)) := by
  set j₀ : ℕ := Nat.ceil (4 / δ)
  obtain ⟨c, hc⟩ := dilation_iter A' δ h0 hA'_size hF_quarter j₀
  set T := linImg A' c
  have hq30 : 30 ≤ Fintype.card F := hA'_30.trans (Finset.card_le_univ A')
  have hq_gt1 : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast (by omega : 1 < Fintype.card F)
  have hT_tenth : (Fintype.card F : ℝ) / 10 ≤ (T.card : ℝ) := by
    rcases hc with h1 | h2
    · exact h1
    · exfalso
      have hj₀ : 4 / δ ≤ (j₀ : ℝ) := Nat.le_ceil (4 / δ)
      have h4 : 4 ≤ (j₀ : ℝ) * δ := (div_le_iff₀ hδ0).mp hj₀
      have hexp : 1 < δ / 2 + (j₀ : ℝ) * (δ / 4) := by linarith
      have hlt : (Fintype.card F : ℝ) < (Fintype.card F : ℝ) ^ (δ / 2 + (j₀ : ℝ) * (δ / 4)) := by
        calc (Fintype.card F : ℝ) = (Fintype.card F : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ < (Fintype.card F : ℝ) ^ (δ / 2 + (j₀ : ℝ) * (δ / 4)) :=
              Real.rpow_lt_rpow_of_exponent_lt hq_gt1 hexp
      have hle : (T.card : ℝ) ≤ (Fintype.card F : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_univ T)
      linarith
  have hT_ne : T.Nonempty := by
    refine ⟨0, (mem_linImg A' c 0).mpr ⟨fun _ => 0, fun _ => h0, by simp⟩⟩
  have hA'_ne : A'.Nonempty := ⟨0, h0⟩
  obtain ⟨ξ, _, hξ_l2⟩ :=
    Impl.Combinatorics.SumsetFoundations.l2_dilation_sumset_lower_bound T A' hT_ne hA'_ne
  let c₁ : Fin (j₀ + 2) → F := @Fin.snoc (j₀ + 1) (fun _ => F) c ξ
  set T₁ := linImg A' c₁
  have hT₁_eq : T₁ = Specs.MainStatement.sumset T (A'.image (ξ * ·)) := linImg_snoc A' c ξ
  have hT₁_half : (Fintype.card F : ℝ) / 2 < (T₁.card : ℝ) := by
    rw [hT₁_eq]
    set u : ℝ := (T.card : ℝ) * (A'.card : ℝ)
    set q : ℝ := (Fintype.card F : ℝ)
    have hq30R : (30 : ℝ) ≤ q := by simpa [q] using (Nat.cast_le (α := ℝ)).mpr hq30
    have hA'30R : (30 : ℝ) ≤ (A'.card : ℝ) := by exact_mod_cast hA'_30
    have hu_ge : 3 * q ≤ u := by
      calc 3 * q = (q / 10) * 30 := by ring
        _ ≤ (T.card : ℝ) * (A'.card : ℝ) := by gcongr
    have hqm1_pos : 0 < q - 1 := by linarith
    have hu_pos : 0 < u := by linarith
    have hden_pos : 0 < u ^ 2 / (q - 1) + u := by positivity
    have hfrac_lt : q / 2 < u ^ 2 / (u ^ 2 / (q - 1) + u) := by
      rw [lt_div_iff₀ hden_pos]
      have hrewrite : (q / 2) * (u ^ 2 / (q - 1) + u) =
          (q * u * (u + q - 1)) / (2 * (q - 1)) := by field_simp; ring
      have hnum : q * u * (u + q - 1) < u ^ 2 * (2 * (q - 1)) := by
        have hdiff : u * (2 * (q - 1) - q) - q * (q - 1) > 0 := by nlinarith
        nlinarith
      have h2qm1_pos : 0 < 2 * (q - 1) := by linarith
      rw [hrewrite, div_lt_iff₀ h2qm1_pos]
      exact hnum
    exact hfrac_lt.trans_le hξ_l2
  have hT₁_nat : Fintype.card F < 2 * T₁.card := by
    have h : (Fintype.card F : ℝ) < (2 * T₁.card : ℕ) := by
      push_cast; linarith
    exact_mod_cast h
  refine ⟨concatVec c₁ c₁, fun x => ?_⟩
  have h_not_disj : ¬ Disjoint T₁ (T₁.image (fun t => x - t)) := by
    intro hdisj
    have hcard_union : (T₁ ∪ T₁.image (fun t => x - t)).card =
        T₁.card + (T₁.image (fun t => x - t)).card := Finset.card_union_of_disjoint hdisj
    have himg_card : (T₁.image (fun t => x - t)).card = T₁.card :=
      Finset.card_image_of_injective T₁ (sub_right_injective)
    have hle : (T₁ ∪ T₁.image (fun t => x - t)).card ≤ Fintype.card F := Finset.card_le_univ _
    omega
  rw [Finset.not_disjoint_iff] at h_not_disj
  rcases h_not_disj with ⟨t₁, ht₁, ht₁_img⟩
  rcases Finset.mem_image.mp ht₁_img with ⟨t₂, ht₂, ht₂_eq⟩
  have hx_mem : x ∈ Specs.MainStatement.sumset T₁ T₁ := by
    rw [Specs.MainStatement.sumset, Finset.mem_image]
    refine ⟨(t₁, t₂), Finset.mem_product.mpr ⟨ht₁, ht₂⟩, ?_⟩
    exact (sub_eq_iff_eq_add.mp ht₂_eq).symm
  rw [linImg_add_self, mem_linImg] at hx_mem
  exact hx_mem

/-! ## Part 3: Rank Reduction Induction -/

private lemma hasLinSurj_step_of_not_inj {F : Type*} [Field F] [DecidableEq F]
    {B : Finset F} {k : ℕ}
    (c : Fin (k + 1) → F)
    (hsurj : ∀ x : F, ∃ v : Fin (k + 1) → F, (∀ i, v i ∈ B) ∧ (∑ i, c i * v i) = x)
    (v₁ v₂ : Fin (k + 1) → F) (hv₁ : ∀ i, v₁ i ∈ B) (hv₂ : ∀ i, v₂ i ∈ B)
    (hne : v₁ ≠ v₂) (heq : (∑ i, c i * v₁ i) = (∑ i, c i * v₂ i)) :
    HasLinSurj (B * (B - B) + B * (B - B)) k := by
  have hdiff_ne : ∃ i₀ : Fin (k + 1), v₁ i₀ ≠ v₂ i₀ := by
    by_contra h
    push_neg at h
    exact hne (funext h)
  rcases hdiff_ne with ⟨i₀, hi₀⟩
  set d : F := v₁ i₀ - v₂ i₀
  have hd : d ≠ 0 := sub_ne_zero.mpr hi₀
  have hsum_zero : (∑ i : Fin (k + 1), c i * (v₁ i - v₂ i)) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, heq, sub_self]
  rw [Fin.sum_univ_succAbove _ i₀] at hsum_zero
  have hci₀ : c i₀ * d = - ∑ j : Fin k, c (i₀.succAbove j) * (v₁ (i₀.succAbove j) - v₂ (i₀.succAbove j)) :=
    eq_neg_of_add_eq_zero_left hsum_zero
  refine ⟨fun j => c (i₀.succAbove j), fun x => ?_⟩
  obtain ⟨a, haB, hax⟩ := hsurj (x * d⁻¹)
  have hxd : (∑ i : Fin (k + 1), c i * (a i * d)) = x := by
    calc (∑ i : Fin (k + 1), c i * (a i * d))
        = (∑ i : Fin (k + 1), (c i * a i) * d) := by
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i : Fin (k + 1), c i * a i) * d := (Finset.sum_mul _ _ _).symm
      _ = (x * d⁻¹) * d := by rw [hax]
      _ = x := by rw [mul_assoc, inv_mul_cancel₀ hd, mul_one]
  rw [Fin.sum_univ_succAbove _ i₀] at hxd
  let w : Fin k → F := fun j =>
    a (i₀.succAbove j) * (v₁ i₀ - v₂ i₀) + a i₀ * (v₂ (i₀.succAbove j) - v₁ (i₀.succAbove j))
  refine ⟨w, ?_, ?_⟩
  · intro j
    have h1 : a (i₀.succAbove j) * (v₁ i₀ - v₂ i₀) ∈ B * (B - B) :=
      Finset.mul_mem_mul (haB _) (Finset.sub_mem_sub (hv₁ i₀) (hv₂ i₀))
    have h2 : a i₀ * (v₂ (i₀.succAbove j) - v₁ (i₀.succAbove j)) ∈ B * (B - B) :=
      Finset.mul_mem_mul (haB i₀) (Finset.sub_mem_sub (hv₂ _) (hv₁ _))
    exact Finset.add_mem_add h1 h2
  · have hterm1 : c i₀ * (a i₀ * d) =
        ∑ j : Fin k, c (i₀.succAbove j) * (a i₀ * (v₂ (i₀.succAbove j) - v₁ (i₀.succAbove j))) := by
      calc c i₀ * (a i₀ * d) = (c i₀ * d) * a i₀ := by ring
        _ = (- ∑ j : Fin k, c (i₀.succAbove j) * (v₁ (i₀.succAbove j) - v₂ (i₀.succAbove j))) * a i₀ := by
            rw [hci₀]
        _ = ∑ j : Fin k, -(c (i₀.succAbove j) * (v₁ (i₀.succAbove j) - v₂ (i₀.succAbove j))) * a i₀ := by
            rw [← Finset.sum_neg_distrib, Finset.sum_mul]
        _ = ∑ j : Fin k, c (i₀.succAbove j) * (a i₀ * (v₂ (i₀.succAbove j) - v₁ (i₀.succAbove j))) := by
            refine Finset.sum_congr rfl fun j _ => by ring
    calc (∑ j : Fin k, c (i₀.succAbove j) * w j)
        = (∑ j : Fin k, c (i₀.succAbove j) * (a (i₀.succAbove j) * d)) +
          (∑ j : Fin k, c (i₀.succAbove j) * (a i₀ * (v₂ (i₀.succAbove j) - v₁ (i₀.succAbove j)))) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by dsimp [w, d]; ring
      _ = (∑ j : Fin k, c (i₀.succAbove j) * (a (i₀.succAbove j) * d)) + c i₀ * (a i₀ * d) := by
            rw [hterm1]
      _ = c i₀ * (a i₀ * d) + ∑ j : Fin k, c (i₀.succAbove j) * (a (i₀.succAbove j) * d) := add_comm _ _
      _ = x := hxd

private lemma not_inj_of_card_pow_lt {F : Type*} [Field F] [Fintype F]
    {B₁ B₂ : Finset F} {k : ℕ} (hk : 1 ≤ k)
    (hlt : B₁.card < B₂.card)
    (hcard_eq : B₁.card ^ k = Fintype.card F)
    (c : Fin k → F) :
    ∃ v₁ v₂ : Fin k → F, (∀ i, v₁ i ∈ B₂) ∧ (∀ i, v₂ i ∈ B₂) ∧
      v₁ ≠ v₂ ∧ (∑ i, c i * v₁ i) = (∑ i, c i * v₂ i) := by
  classical
  let P := Fintype.piFinset (fun _ : Fin k => B₂)
  let f : P → F := fun v => ∑ i, c i * v.1 i
  have hP_card : Fintype.card P = B₂.card ^ k := by
    rw [Fintype.card_coe, Fintype.card_piFinset]
    simp
  have hF_lt : Fintype.card F < Fintype.card P := by
    rw [hP_card, ← hcard_eq]
    exact Nat.pow_lt_pow_left hlt (by omega)
  obtain ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩, hne, hfv⟩ := Fintype.exists_ne_map_eq_of_card_lt f hF_lt
  rw [Fintype.mem_piFinset] at hv₁ hv₂
  exact ⟨v₁, v₂, hv₁, hv₂, fun h => hne (Subtype.ext h), hfv⟩

private lemma rank_reduction_bound :
    ∀ (k : ℕ) (n : ℕ) (p : Specs.CombinatoricsHelpers.PolyExpr n),
      ∃ C : ℝ, 0 < C ∧
        ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
          (A' : Finset F) (K' : ℝ),
          1 ≤ K' → (0 : F) ∈ A' → (1 : F) ∈ A' →
          ((Specs.MainStatement.sumset
            (Specs.MainStatement.prodset A' A')
            ((Specs.MainStatement.prodset A' A').image (-·))).card : ℝ) ≤ K' * (A'.card : ℝ) →
          (0 : F) ∈ Specs.CombinatoricsHelpers.evalPolySet F A' p →
          (1 : F) ∈ Specs.CombinatoricsHelpers.evalPolySet F A' p →
          HasLinSurj (Specs.CombinatoricsHelpers.evalPolySet F A' p) (k + 1) →
          ∃ G : Subfield F,
            (Specs.CombinatoricsHelpers.evalPolySet F A' p : Set F) ⊆ (G : Set F) ∧
            (Nat.card G : ℝ) ≤ C * K' ^ C * (A'.card : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro n p
    obtain ⟨C_p, hC_p_pos, hpoly⟩ := Impl.SumProduct.PolynomialEstimate.iterated_poly_estimate n p
    refine ⟨C_p, hC_p_pos, fun F _ _ _ A' K' hK' _ h1A' hA'bound _ _ hsurj => ?_⟩
    rcases hsurj with ⟨c, hc⟩
    have hle : Fintype.card F ≤ (Specs.CombinatoricsHelpers.evalPolySet F A' p).card := by
      let g : {b : F // b ∈ Specs.CombinatoricsHelpers.evalPolySet F A' p} → F := fun b => c 0 * b.1
      have hg_surj : Function.Surjective g := by
        intro x
        obtain ⟨v, hv, rfl⟩ := hc x
        exact ⟨⟨v 0, hv 0⟩, by simp [g]⟩
      have hcard := Fintype.card_le_of_surjective g hg_surj
      simpa [Fintype.card_coe] using hcard
    refine ⟨⊤, fun _ _ => trivial, ?_⟩
    rw [nat_card_subfield_top]
    have h1 : (Fintype.card F : ℝ) ≤
        ((Specs.CombinatoricsHelpers.evalPolySet F A' p).card : ℝ) := Nat.cast_le.mpr hle
    exact h1.trans (hpoly F A' K' hK' h1A' hA'bound)
  | succ k ih =>
    intro n p
    let p₁ := polyStep p
    let p₂ := polyStep (polyAdd p p)
    let p₃ := polyStep (polyMul p p)
    obtain ⟨C₀, hC₀_pos, hpoly₀⟩ := Impl.SumProduct.PolynomialEstimate.iterated_poly_estimate n p
    obtain ⟨C₁, hC₁_pos, hih₁⟩ := ih _ p₁
    obtain ⟨C₂, hC₂_pos, hih₂⟩ := ih _ p₂
    obtain ⟨C₃, hC₃_pos, hih₃⟩ := ih _ p₃
    let C : ℝ := max C₀ (max C₁ (max C₂ C₃))
    have hC_pos : 0 < C := lt_of_lt_of_le hC₀_pos (le_max_left _ _)
    refine ⟨C, hC_pos, fun F _ _ _ A' K' hK' h0A' h1A' hA'bound h0B h1B hsurj => ?_⟩
    set B := Specs.CombinatoricsHelpers.evalPolySet F A' p
    rcases hsurj with ⟨c, hc⟩
    by_cases hinj : ∃ v₁ v₂ : Fin (k + 2) → F,
        (∀ i, v₁ i ∈ B) ∧ (∀ i, v₂ i ∈ B) ∧ v₁ ≠ v₂ ∧ (∑ i, c i * v₁ i) = (∑ i, c i * v₂ i)
    · rcases hinj with ⟨v₁, v₂, hv₁, hv₂, hne, heq⟩
      have hsurj₁ : HasLinSurj (Specs.CombinatoricsHelpers.evalPolySet F A' p₁) (k + 1) := by
        dsimp [p₁]
        rw [evalPolySet_polyStep]
        exact hasLinSurj_step_of_not_inj c hc v₁ v₂ hv₁ hv₂ hne heq
      have hB_sub : B ⊆ Specs.CombinatoricsHelpers.evalPolySet F A' p₁ := by
        dsimp [p₁]
        rw [evalPolySet_polyStep]
        exact subset_step_of_zero_one h0B h1B
      obtain ⟨G, hBG₁, hGcard⟩ := hih₁ F A' K' hK' h0A' h1A' hA'bound
        (hB_sub h0B) (hB_sub h1B) hsurj₁
      refine ⟨G, Set.Subset.trans (Finset.coe_subset.mpr hB_sub) hBG₁, ?_⟩
      have hC₁_le : C₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
      calc (Nat.card G : ℝ) ≤ C₁ * K' ^ C₁ * (A'.card : ℝ) := hGcard
        _ ≤ C * K' ^ C * (A'.card : ℝ) := by gcongr; exact hK'
    · push_neg at hinj
      let P := Fintype.piFinset (fun _ : Fin (k + 2) => B)
      let f : P → F := fun v => ∑ i, c i * v.1 i
      have hf_bij : Function.Bijective f := by
        constructor
        · rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ hfv
          rw [Fintype.mem_piFinset] at hv₁ hv₂
          by_contra hne
          exact hinj v₁ v₂ hv₁ hv₂ (fun h => hne (Subtype.ext h)) hfv
        · intro x
          obtain ⟨v, hv, rfl⟩ := hc x
          exact ⟨⟨v, Fintype.mem_piFinset.mpr hv⟩, rfl⟩
      have hcard_eq : B.card ^ (k + 2) = Fintype.card F := by
        have hP_card : Fintype.card P = B.card ^ (k + 2) := by
          rw [Fintype.card_coe, Fintype.card_piFinset]
          simp
        rw [← hP_card]
        exact Fintype.card_of_bijective hf_bij
      by_cases hadd_lt : B.card < (B + B).card
      · have hB_sub_add : B ⊆ B + B := fun b hb => by simpa using Finset.add_mem_add hb h0B
        obtain ⟨v₁, v₂, hv₁, hv₂, hne, heq⟩ :=
          not_inj_of_card_pow_lt (by omega : 1 ≤ k + 2) hadd_lt hcard_eq c
        have hsurj_add : ∀ x : F, ∃ v : Fin (k + 2) → F, (∀ i, v i ∈ B + B) ∧ (∑ i, c i * v i) = x := by
          intro x
          obtain ⟨v, hv, hvx⟩ := hc x
          exact ⟨v, fun i => hB_sub_add (hv i), hvx⟩
        have hsurj₂ : HasLinSurj (Specs.CombinatoricsHelpers.evalPolySet F A' p₂) (k + 1) := by
          dsimp [p₂]
          rw [evalPolySet_polyStep, evalPolySet_polyAdd]
          exact hasLinSurj_step_of_not_inj c hsurj_add v₁ v₂ hv₁ hv₂ hne heq
        have hB_sub₂ : B ⊆ Specs.CombinatoricsHelpers.evalPolySet F A' p₂ := by
          dsimp [p₂]
          rw [evalPolySet_polyStep, evalPolySet_polyAdd]
          exact hB_sub_add.trans (subset_step_of_zero_one (hB_sub_add h0B) (hB_sub_add h1B))
        obtain ⟨G, hBG₂, hGcard⟩ := hih₂ F A' K' hK' h0A' h1A' hA'bound
          (hB_sub₂ h0B) (hB_sub₂ h1B) hsurj₂
        refine ⟨G, Set.Subset.trans (Finset.coe_subset.mpr hB_sub₂) hBG₂, ?_⟩
        have hC₂_le : C₂ ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
        calc (Nat.card G : ℝ) ≤ C₂ * K' ^ C₂ * (A'.card : ℝ) := hGcard
          _ ≤ C * K' ^ C * (A'.card : ℝ) := by gcongr; exact hK'
      · by_cases hmul_lt : B.card < (B * B).card
        · have hB_sub_mul : B ⊆ B * B := fun b hb => by simpa using Finset.mul_mem_mul hb h1B
          obtain ⟨v₁, v₂, hv₁, hv₂, hne, heq⟩ :=
            not_inj_of_card_pow_lt (by omega : 1 ≤ k + 2) hmul_lt hcard_eq c
          have hsurj_mul : ∀ x : F, ∃ v : Fin (k + 2) → F, (∀ i, v i ∈ B * B) ∧ (∑ i, c i * v i) = x := by
            intro x
            obtain ⟨v, hv, hvx⟩ := hc x
            exact ⟨v, fun i => hB_sub_mul (hv i), hvx⟩
          have hsurj₃ : HasLinSurj (Specs.CombinatoricsHelpers.evalPolySet F A' p₃) (k + 1) := by
            dsimp [p₃]
            rw [evalPolySet_polyStep, evalPolySet_polyMul]
            exact hasLinSurj_step_of_not_inj c hsurj_mul v₁ v₂ hv₁ hv₂ hne heq
          have hB_sub₃ : B ⊆ Specs.CombinatoricsHelpers.evalPolySet F A' p₃ := by
            dsimp [p₃]
            rw [evalPolySet_polyStep, evalPolySet_polyMul]
            exact hB_sub_mul.trans (subset_step_of_zero_one (hB_sub_mul h0B) (hB_sub_mul h1B))
          obtain ⟨G, hBG₃, hGcard⟩ := hih₃ F A' K' hK' h0A' h1A' hA'bound
            (hB_sub₃ h0B) (hB_sub₃ h1B) hsurj₃
          refine ⟨G, Set.Subset.trans (Finset.coe_subset.mpr hB_sub₃) hBG₃, ?_⟩
          have hC₃_le : C₃ ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
          calc (Nat.card G : ℝ) ≤ C₃ * K' ^ C₃ * (A'.card : ℝ) := hGcard
            _ ≤ C * K' ^ C * (A'.card : ℝ) := by gcongr; exact hK'
        · push_neg at hadd_lt hmul_lt
          have hB_sub_add : B ⊆ B + B := fun b hb => by simpa using Finset.add_mem_add hb h0B
          have hB_sub_mul : B ⊆ B * B := fun b hb => by simpa using Finset.mul_mem_mul hb h1B
          have hadd_eq : B + B = B := (Finset.eq_of_subset_of_card_le hB_sub_add hadd_lt).symm
          have hmul_eq : B * B = B := (Finset.eq_of_subset_of_card_le hB_sub_mul hmul_lt).symm
          have hadd_closed : ∀ a ∈ B, ∀ b ∈ B, a + b ∈ B := fun a ha b hb =>
            hadd_eq ▸ Finset.add_mem_add ha hb
          have hmul_closed : ∀ a ∈ B, ∀ b ∈ B, a * b ∈ B := fun a ha b hb =>
            hmul_eq ▸ Finset.mul_mem_mul ha hb
          let G := subfieldOfClosed B h0B h1B hadd_closed hmul_closed
          refine ⟨G, fun _ hx => hx, ?_⟩
          rw [nat_card_subfieldOfClosed]
          have h0 := hpoly₀ F A' K' hK' h1A' hA'bound
          have hC₀_le : C₀ ≤ C := le_max_left _ _
          calc (B.card : ℝ) ≤ C₀ * K' ^ C₀ * (A'.card : ℝ) := h0
            _ ≤ C * K' ^ C * (A'.card : ℝ) := by gcongr; exact hK'

/-! ## Part 4: Covering and Main Theorem 4.3 -/

private lemma le_two_pow_ceil (x : ℝ) : x ≤ (2 : ℝ) ^ (Nat.ceil x : ℝ) := by
  have hx : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
  have hnat : Nat.ceil x ≤ 2 ^ Nat.ceil x := (Nat.lt_pow_self (by norm_num : 1 < 2)).le
  have hreal : (Nat.ceil x : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil x : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).mpr hnat
    simpa [Real.rpow_natCast] using this
  exact hx.trans hreal

private lemma covering_of_subfield {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (A_dil A₂ : Finset F) (G : Subfield F) (c₁ C₁ K : ℝ)
    (hc₁_pos : 0 < c₁) (hK : 2 ≤ K)
    (hA_dil_pos : 0 < A_dil.card)
    (hA₂_sub : A₂ ⊆ A_dil) (hA₂_30 : 30 ≤ A₂.card)
    (hA₂_size : c₁ * K ^ (-C₁) * (A_dil.card : ℝ) ≤ (A₂.card : ℝ))
    (hA₂G : ∀ a ∈ A₂, a ∈ G)
    (hsum : ((Specs.MainStatement.sumset A_dil A_dil).card : ℝ) ≤ K * (A_dil.card : ℝ))
    (hprod : ((Specs.MainStatement.prodset A_dil A_dil).card : ℝ) ≤ K * (A_dil.card : ℝ)) :
    ∃ X' : Finset F,
      (X'.card : ℝ) ≤ 2 * c₁⁻¹ ^ 2 * K ^ (2 * C₁ + 2) ∧
      ∀ a ∈ A_dil, a ∈ G ∨ a ∈ X' := by
  classical
  have hK_pos : 0 < K := by linarith
  have hA₂_ne : A₂.Nonempty := Finset.card_pos.mp (by omega)
  have hcov_sum : ((Specs.MainStatement.sumset A₂ A_dil).card : ℝ) ≤
      (c₁⁻¹ * K ^ (C₁ + 1)) * (A₂.card : ℝ) := by
    have hsub : Specs.MainStatement.sumset A₂ A_dil ⊆
        Specs.MainStatement.sumset A_dil A_dil := by
      rw [sumset_eq_add, sumset_eq_add]
      exact Finset.add_subset_add hA₂_sub (Finset.Subset.refl _)
    have hcancel : c₁⁻¹ * K ^ (C₁ + 1) * (c₁ * K ^ (-C₁)) = K := by
      rw [Real.rpow_add hK_pos, Real.rpow_one, Real.rpow_neg hK_pos.le]
      field_simp [hc₁_pos.ne']
    calc ((Specs.MainStatement.sumset A₂ A_dil).card : ℝ)
        ≤ ((Specs.MainStatement.sumset A_dil A_dil).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ ≤ K * (A_dil.card : ℝ) := hsum
      _ = (c₁⁻¹ * K ^ (C₁ + 1)) * (c₁ * K ^ (-C₁) * (A_dil.card : ℝ)) := by
          rw [← mul_assoc, hcancel]
      _ ≤ (c₁⁻¹ * K ^ (C₁ + 1)) * (A₂.card : ℝ) := by gcongr
  obtain ⟨Y, _, hY_card, hY_cov⟩ :=
    Impl.Combinatorics.SumsetFoundations.ruzsa_covering
      A₂ A_dil (c₁⁻¹ * K ^ (C₁ + 1)) hA₂_ne hcov_sum
  let cosetPart (y : F) : Finset F := A_dil.filter (fun a => ∃ g ∈ G, a = y + g)
  have hcoset_bound : ∀ y ∈ Y, y ∉ G →
      ((cosetPart y).card : ℝ) ≤ 2 * c₁⁻¹ * K ^ (C₁ + 1) := by
    intro y _hyY hyG
    let B₀ := A₂.erase 0
    have hB₀_sub : B₀ ⊆ A_dil := (Finset.erase_subset 0 A₂).trans hA₂_sub
    have hB₀_ge : A₂.card - 1 ≤ B₀.card := Finset.pred_card_le_card_erase
    have hB₀_card : (A₂.card : ℝ) / 2 ≤ (B₀.card : ℝ) := by
      have h2 : A₂.card ≤ 2 * B₀.card := by omega
      have : (A₂.card : ℝ) ≤ 2 * (B₀.card : ℝ) := by exact_mod_cast h2
      linarith
    have hB₀_ne : B₀.Nonempty := Finset.card_pos.mp (by omega)
    have hpair_disj : Set.PairwiseDisjoint (cosetPart y : Set F) (fun x => B₀.image (x * ·)) := by
      intro x hx x' hx' hxx'
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hzx hzx'
      rcases Finset.mem_image.mp hzx with ⟨b₁, hb₁, rfl⟩
      rcases Finset.mem_image.mp hzx' with ⟨b₂, hb₂, hbx⟩
      have hb₁0 : b₁ ≠ 0 := (Finset.mem_erase.mp hb₁).1
      have hb₁G : b₁ ∈ G := hA₂G b₁ (Finset.mem_erase.mp hb₁).2
      have hb₂G : b₂ ∈ G := hA₂G b₂ (Finset.mem_erase.mp hb₂).2
      by_cases hb12 : b₁ = b₂
      · subst hb12
        exact hxx' (mul_right_cancel₀ hb₁0 hbx.symm)
      · have hdiff_b : b₁ - b₂ ≠ 0 := sub_ne_zero.mpr hb12
        have hdiff_bG : b₁ - b₂ ∈ G := G.sub_mem hb₁G hb₂G
        rcases (Finset.mem_filter.mp hx).2 with ⟨g₁, hg₁, rfl⟩
        rcases (Finset.mem_filter.mp hx').2 with ⟨g₂, hg₂, rfl⟩
        have hdiff_x : (y + g₂) - (y + g₁) = g₂ - g₁ := by ring
        have hdiff_xG : (y + g₂) - (y + g₁) ∈ G := hdiff_x ▸ G.sub_mem hg₂ hg₁
        have heq_mul : (y + g₁) * (b₁ - b₂) = ((y + g₂) - (y + g₁)) * b₂ := by
          linear_combination hbx.symm
        have hxG : y + g₁ ∈ G := by
          have : y + g₁ = (((y + g₂) - (y + g₁)) * b₂) * (b₁ - b₂)⁻¹ := by
            rw [← heq_mul, mul_assoc, mul_inv_cancel₀ hdiff_b, mul_one]
          rw [this]
          exact G.mul_mem (G.mul_mem hdiff_xG hb₂G) (G.inv_mem hdiff_bG)
        have hy_mem : y ∈ G := by
          have : y = (y + g₁) - g₁ := by ring
          rw [this]
          exact G.sub_mem hxG hg₁
        exact hyG hy_mem
    have hunion_sub : (cosetPart y).biUnion (fun x => B₀.image (x * ·)) ⊆
        Specs.MainStatement.prodset A_dil A_dil := by
      intro z hz
      rcases Finset.mem_biUnion.mp hz with ⟨x, hx, hzx⟩
      rcases Finset.mem_image.mp hzx with ⟨b, hb, rfl⟩
      have hxA : x ∈ A_dil := (Finset.mem_filter.mp hx).1
      exact Finset.mem_image.mpr ⟨(x, b), Finset.mem_product.mpr ⟨hxA, hB₀_sub hb⟩, rfl⟩
    have hcard_eq_each : ∀ x ∈ cosetPart y, (B₀.image (x * ·)).card = B₀.card := by
      intro x hx
      rcases (Finset.mem_filter.mp hx).2 with ⟨g, hg, rfl⟩
      have hx0 : y + g ≠ 0 := by
        intro h0
        have hy_mem : y = -g := eq_neg_of_add_eq_zero_left h0
        exact hyG (hy_mem ▸ G.neg_mem hg)
      exact card_image_mul_left B₀ hx0
    have hsum_card : (cosetPart y).card * B₀.card ≤
        (Specs.MainStatement.prodset A_dil A_dil).card := by
      calc (cosetPart y).card * B₀.card
          = ∑ x ∈ cosetPart y, (B₀.image (x * ·)).card := by
            rw [Finset.sum_congr rfl hcard_eq_each, Finset.sum_const, smul_eq_mul]
        _ = ((cosetPart y).biUnion (fun x => B₀.image (x * ·))).card :=
            (Finset.card_biUnion (fun x hx x' hx' hne => hpair_disj hx hx' hne)).symm
        _ ≤ (Specs.MainStatement.prodset A_dil A_dil).card :=
            Finset.card_le_card hunion_sub
    have hB₀_lower : (c₁ / 2) * K ^ (-C₁) * (A_dil.card : ℝ) ≤ (B₀.card : ℝ) := by
      calc (c₁ / 2) * K ^ (-C₁) * (A_dil.card : ℝ)
          = (c₁ * K ^ (-C₁) * (A_dil.card : ℝ)) / 2 := by ring
        _ ≤ (A₂.card : ℝ) / 2 := by linarith
        _ ≤ (B₀.card : ℝ) := hB₀_card
    have hB₀_pos : (0 : ℝ) < (B₀.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hB₀_ne
    have hprod_le : ((cosetPart y).card : ℝ) * ((c₁ / 2) * K ^ (-C₁) * (A_dil.card : ℝ)) ≤
        K * (A_dil.card : ℝ) := by
      calc ((cosetPart y).card : ℝ) * ((c₁ / 2) * K ^ (-C₁) * (A_dil.card : ℝ))
          ≤ ((cosetPart y).card : ℝ) * (B₀.card : ℝ) := by gcongr
        _ ≤ ((Specs.MainStatement.prodset A_dil A_dil).card : ℝ) := by exact_mod_cast hsum_card
        _ ≤ K * (A_dil.card : ℝ) := hprod
    have hAdil_pos : (0 : ℝ) < (A_dil.card : ℝ) := by exact_mod_cast hA_dil_pos
    have hcancel_Adil : ((cosetPart y).card : ℝ) * ((c₁ / 2) * K ^ (-C₁)) ≤ K := by
      have : ((cosetPart y).card : ℝ) * ((c₁ / 2) * K ^ (-C₁)) * (A_dil.card : ℝ) ≤
          K * (A_dil.card : ℝ) := by
        calc _ = ((cosetPart y).card : ℝ) * ((c₁ / 2) * K ^ (-C₁) * (A_dil.card : ℝ)) := by ring
          _ ≤ K * (A_dil.card : ℝ) := hprod_le
      exact le_of_mul_le_mul_right this hAdil_pos
    have hc_inv_pos : 0 < 2 * c₁⁻¹ * K ^ C₁ := by positivity
    calc ((cosetPart y).card : ℝ)
        = ((cosetPart y).card : ℝ) * ((c₁ / 2) * K ^ (-C₁)) * (2 * c₁⁻¹ * K ^ C₁) := by
          rw [Real.rpow_neg hK_pos.le]
          field_simp [hc₁_pos.ne']
      _ ≤ K * (2 * c₁⁻¹ * K ^ C₁) := mul_le_mul_of_nonneg_right hcancel_Adil hc_inv_pos.le
      _ = 2 * c₁⁻¹ * K ^ (C₁ + 1) := by
          rw [Real.rpow_add hK_pos, Real.rpow_one]; ring
  let Y_out := Y.filter (fun y => y ∉ G)
  let X' : Finset F := Y_out.biUnion cosetPart
  refine ⟨X', ?_, ?_⟩
  · have hX'_card : (X'.card : ℝ) ≤ ∑ y ∈ Y_out, ((cosetPart y).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hsum_le : ∑ y ∈ Y_out, ((cosetPart y).card : ℝ) ≤
        (Y_out.card : ℝ) * (2 * c₁⁻¹ * K ^ (C₁ + 1)) := by
      calc ∑ y ∈ Y_out, ((cosetPart y).card : ℝ)
          ≤ ∑ _y ∈ Y_out, (2 * c₁⁻¹ * K ^ (C₁ + 1)) := by
            refine Finset.sum_le_sum fun y hy => ?_
            have hy' := Finset.mem_filter.mp hy
            exact hcoset_bound y hy'.1 hy'.2
        _ = (Y_out.card : ℝ) * (2 * c₁⁻¹ * K ^ (C₁ + 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hYout_le : (Y_out.card : ℝ) ≤ c₁⁻¹ * K ^ (C₁ + 1) := by
      have h1 : (Y_out.card : ℝ) ≤ (Y.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
      exact h1.trans hY_card
    calc (X'.card : ℝ)
        ≤ (Y_out.card : ℝ) * (2 * c₁⁻¹ * K ^ (C₁ + 1)) := hX'_card.trans hsum_le
      _ ≤ (c₁⁻¹ * K ^ (C₁ + 1)) * (2 * c₁⁻¹ * K ^ (C₁ + 1)) := by gcongr
      _ = 2 * c₁⁻¹ ^ 2 * (K ^ (C₁ + 1) * K ^ (C₁ + 1)) := by ring
      _ = 2 * c₁⁻¹ ^ 2 * K ^ (2 * C₁ + 2) := by
          rw [← Real.rpow_add hK_pos]; ring_nf
  · intro a ha
    obtain ⟨y, hyY, u₁, hu₁, u₂, hu₂, hcov_eq⟩ := hY_cov a ha
    have hu_diff : a = y + (u₂ - u₁) := by linear_combination hcov_eq
    have hu_diffG : u₂ - u₁ ∈ G := G.sub_mem (hA₂G u₂ hu₂) (hA₂G u₁ hu₁)
    by_cases hyG : y ∈ G
    · left
      rw [hu_diff]
      exact G.add_mem hyG hu_diffG
    · right
      refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_filter.mpr ⟨hyY, hyG⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨ha, u₂ - u₁, hu_diffG, hu_diff⟩

theorem theorem4_3 : Specs.MainStatement.Theorem4_3_Prop := by
  intro δ hδ0 _hδ1
  obtain ⟨c₁, C₁, C₁', hc₁_pos, hC₁_pos, _hC₁'_pos, hkt⟩ :=
    Impl.SumProduct.PolynomialEstimate.katz_tao_lemma_2_4
  let j₀ : ℕ := Nat.ceil (4 / δ)
  let k₀ : ℕ := (j₀ + 2) + (j₀ + 2)
  have hk₀_eq : k₀ = (k₀ - 1) + 1 := by omega
  obtain ⟨C_poly, hC_poly_pos, hrank⟩ :=
    rank_reduction_bound (k₀ - 1) 1 (Specs.CombinatoricsHelpers.PolyExpr.var (0 : Fin 1))
  let N₁ : ℕ := Nat.ceil (max 30 (max c₁⁻¹ 16))
  let M_deg : ℕ := Nat.ceil (2 / δ)
  let C_small : ℝ := ((N₁ : ℝ) + C₁) * (M_deg : ℝ)
  let N₂ : ℕ := Nat.ceil (max (4 * max 1 C₁') C_poly)
  let C_G : ℝ := 1 + (N₂ : ℝ) + ((N₂ : ℝ) + C₁) * C_poly
  let N₃ : ℕ := Nat.ceil (2 * c₁⁻¹ ^ 2)
  let C_X : ℝ := (N₃ : ℝ) + 2 * C₁ + 2
  let C : ℝ := max C_small (max C_G C_X)
  have hC_pos : 0 < C := by
    have hCX_pos : 0 < C_X := by positivity
    exact lt_of_lt_of_le hCX_pos ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, hC_pos, fun K hK F _ _ _ A hA_size hA_sum hA_prod => ?_⟩
  have hK1 : 1 ≤ K := by linarith
  have hK_pos : 0 < K := by linarith
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hA_gt1 : (1 : ℝ) < (A.card : ℝ) := by
    have hF2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    have hF1 : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast (by omega : 1 < Fintype.card F)
    have hpow1 : (1 : ℝ) < (Fintype.card F : ℝ) ^ δ := Real.one_lt_rpow hF1 hδ0
    exact hpow1.trans hA_size
  have hA_pos : 0 < A.card := by
    have : (0 : ℝ) < (A.card : ℝ) := by linarith
    exact_mod_cast this
  have hA_ne : A.Nonempty := Finset.card_pos.mp hA_pos
  by_cases hsmall : (Fintype.card F : ℝ) ≤ K ^ C_small
  · refine ⟨⊤, 1, ∅, one_ne_zero, ?_, ?_, fun a _ => Or.inl ⟨a, trivial, by simp⟩⟩
    · rw [nat_card_subfield_top]
      have hKC : K ^ C_small ≤ K ^ C := Real.rpow_le_rpow_of_exponent_le hK1 (le_max_left _ _)
      have hA1 : (1 : ℝ) ≤ (A.card : ℝ) := le_of_lt hA_gt1
      calc (Fintype.card F : ℝ) ≤ K ^ C_small := hsmall
        _ ≤ K ^ C := hKC
        _ = K ^ C * 1 := (mul_one _).symm
        _ ≤ K ^ C * (A.card : ℝ) := by gcongr
    · simp only [Finset.card_empty, Nat.cast_zero]
      exact (Real.rpow_pos_of_pos hK_pos _).le
  · push_neg at hsmall
    have hM_ge : 2 / δ ≤ (M_deg : ℝ) := Nat.le_ceil (2 / δ)
    have hB_le_small : (max 30 (max c₁⁻¹ 16) * K ^ C₁) ^ (M_deg : ℝ) ≤ K ^ C_small := by
      have hmax_le : max 30 (max c₁⁻¹ 16) ≤ K ^ (N₁ : ℝ) := by
        calc max 30 (max c₁⁻¹ 16) ≤ (2 : ℝ) ^ (N₁ : ℝ) := le_two_pow_ceil _
          _ ≤ K ^ (N₁ : ℝ) := Real.rpow_le_rpow (by norm_num) hK (Nat.cast_nonneg N₁)
      have hbase : max 30 (max c₁⁻¹ 16) * K ^ C₁ ≤ K ^ ((N₁ : ℝ) + C₁) := by
        rw [Real.rpow_add hK_pos]
        gcongr
      have hbase_pos : 0 ≤ max 30 (max c₁⁻¹ 16) * K ^ C₁ := by positivity
      calc (max 30 (max c₁⁻¹ 16) * K ^ C₁) ^ (M_deg : ℝ)
          ≤ (K ^ ((N₁ : ℝ) + C₁)) ^ (M_deg : ℝ) :=
            Real.rpow_le_rpow hbase_pos hbase (Nat.cast_nonneg M_deg)
        _ = K ^ C_small := by
            rw [← Real.rpow_mul hK_pos.le]
    have hF_half_gt : max 30 (max c₁⁻¹ 16) * K ^ C₁ < (Fintype.card F : ℝ) ^ (δ / 2) := by
      have h1 : (max 30 (max c₁⁻¹ 16) * K ^ C₁) ^ (M_deg : ℝ) < (Fintype.card F : ℝ) :=
        hB_le_small.trans_lt hsmall
      have hbase_ge1 : 1 ≤ max 30 (max c₁⁻¹ 16) * K ^ C₁ := by
        have h30 : (1 : ℝ) ≤ max 30 (max c₁⁻¹ 16) := le_trans (by norm_num) (le_max_left _ _)
        have hKC1 : 1 ≤ K ^ C₁ := Real.one_le_rpow hK1 hC₁_pos.le
        exact one_le_mul_of_one_le_of_one_le h30 hKC1
      have hM_mul : 1 ≤ (M_deg : ℝ) * (δ / 2) := by
        have : 2 ≤ (M_deg : ℝ) * δ := (div_le_iff₀ hδ0).mp hM_ge
        linarith
      have hpow_le : max 30 (max c₁⁻¹ 16) * K ^ C₁ ≤
          ((max 30 (max c₁⁻¹ 16) * K ^ C₁) ^ (M_deg : ℝ)) ^ (δ / 2) := by
        rw [← Real.rpow_mul (by linarith)]
        calc max 30 (max c₁⁻¹ 16) * K ^ C₁
            = (max 30 (max c₁⁻¹ 16) * K ^ C₁) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (max 30 (max c₁⁻¹ 16) * K ^ C₁) ^ ((M_deg : ℝ) * (δ / 2)) :=
              Real.rpow_le_rpow_of_exponent_le hbase_ge1 hM_mul
      have hpow_lt : ((max 30 (max c₁⁻¹ 16) * K ^ C₁) ^ (M_deg : ℝ)) ^ (δ / 2) <
          (Fintype.card F : ℝ) ^ (δ / 2) :=
        Real.rpow_lt_rpow (by positivity) h1 (by positivity)
      exact hpow_le.trans_lt hpow_lt
    have hF_half_30 : (30 : ℝ) < (Fintype.card F : ℝ) ^ (δ / 2) := by
      have h30 : (30 : ℝ) ≤ max 30 (max c₁⁻¹ 16) * K ^ C₁ := by
        have h1 : (30 : ℝ) ≤ max 30 (max c₁⁻¹ 16) := le_max_left _ _
        have hKC1 : 1 ≤ K ^ C₁ := Real.one_le_rpow hK1 hC₁_pos.le
        calc (30 : ℝ) = 30 * 1 := (mul_one _).symm
          _ ≤ max 30 (max c₁⁻¹ 16) * K ^ C₁ := mul_le_mul h1 hKC1 zero_le_one (by positivity)
      exact h30.trans_lt hF_half_gt
    have hF_half_c₁ : c₁⁻¹ * K ^ C₁ < (Fintype.card F : ℝ) ^ (δ / 2) := by
      have hc1 : c₁⁻¹ ≤ max 30 (max c₁⁻¹ 16) := (le_max_left _ _).trans (le_max_right _ _)
      have hKC1 : 0 ≤ K ^ C₁ := (Real.rpow_pos_of_pos hK_pos _).le
      exact (mul_le_mul_of_nonneg_right hc1 hKC1).trans_lt hF_half_gt
    have hF_quarter : (2 : ℝ) ≤ (Fintype.card F : ℝ) ^ (δ / 4) := by
      have h16 : (16 : ℝ) ≤ max 30 (max c₁⁻¹ 16) * K ^ C₁ := by
        have h1 : (16 : ℝ) ≤ max 30 (max c₁⁻¹ 16) := (le_max_right _ _).trans (le_max_right _ _)
        have hKC1 : 1 ≤ K ^ C₁ := Real.one_le_rpow hK1 hC₁_pos.le
        calc (16 : ℝ) = 16 * 1 := (mul_one _).symm
          _ ≤ max 30 (max c₁⁻¹ 16) * K ^ C₁ := mul_le_mul h1 hKC1 zero_le_one (by positivity)
      have hlt16 : (16 : ℝ) < (Fintype.card F : ℝ) ^ (δ / 2) := h16.trans_lt hF_half_gt
      have h2_sq : (2 : ℝ) ^ 2 < ((Fintype.card F : ℝ) ^ (δ / 4)) ^ 2 := by
        have hsq : ((Fintype.card F : ℝ) ^ (δ / 4)) ^ 2 = (Fintype.card F : ℝ) ^ (δ / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
          ring_nf
        rw [hsq]
        linarith
      exact le_of_lt (lt_of_pow_lt_pow_left₀ 2 (Real.rpow_pos_of_pos hq_pos _).le h2_sq)
    -- Apply Katz-Tao Lemma 2.4 to A
    obtain ⟨A₁, hA₁A, _, hA₁_size, hA₁_bound⟩ := hkt F A K hA_ne hK1 hA_sum hA_prod
    have hA₁_gt : (Fintype.card F : ℝ) ^ (δ / 2) < (A₁.card : ℝ) := by
      have hF_split : (Fintype.card F : ℝ) ^ δ =
          (Fintype.card F : ℝ) ^ (δ / 2) * (Fintype.card F : ℝ) ^ (δ / 2) := by
        rw [← Real.rpow_add hq_pos]; ring_nf
      have hc₁_lt : 1 < c₁ * K ^ (-C₁) * (Fintype.card F : ℝ) ^ (δ / 2) := by
        have hmul : c₁⁻¹ * K ^ C₁ * (c₁ * K ^ (-C₁)) = 1 := by
          rw [Real.rpow_neg hK_pos.le]
          field_simp [hc₁_pos.ne']
        have hpos_prod : 0 < c₁ * K ^ (-C₁) := by positivity
        calc (1 : ℝ) = (c₁⁻¹ * K ^ C₁) * (c₁ * K ^ (-C₁)) := hmul.symm
          _ < (Fintype.card F : ℝ) ^ (δ / 2) * (c₁ * K ^ (-C₁)) :=
              mul_lt_mul_of_pos_right hF_half_c₁ hpos_prod
          _ = c₁ * K ^ (-C₁) * (Fintype.card F : ℝ) ^ (δ / 2) := by ring
      calc (Fintype.card F : ℝ) ^ (δ / 2)
          < (c₁ * K ^ (-C₁) * (Fintype.card F : ℝ) ^ (δ / 2)) * (Fintype.card F : ℝ) ^ (δ / 2) :=
            lt_mul_of_one_lt_left (Real.rpow_pos_of_pos hq_pos _) hc₁_lt
        _ = c₁ * K ^ (-C₁) * (Fintype.card F : ℝ) ^ δ := by rw [hF_split]; ring
        _ ≤ c₁ * K ^ (-C₁) * (A.card : ℝ) := by gcongr
        _ ≤ (A₁.card : ℝ) := hA₁_size
    have hA₁_30 : 30 ≤ A₁.card := by
      have : (30 : ℝ) < (A₁.card : ℝ) := hF_half_30.trans hA₁_gt
      exact Nat.le_of_lt (by exact_mod_cast this)
    -- Pick nonzero ξ ∈ A₁ and dilate by ξ⁻¹
    have hA₁_erase_ne : (A₁.erase 0).Nonempty := Finset.card_pos.mp (by
      have := Finset.pred_card_le_card_erase (a := (0 : F)) (s := A₁)
      omega)
    obtain ⟨ξ, hξ_mem⟩ := hA₁_erase_ne
    have hξ0 : ξ ≠ 0 := (Finset.mem_erase.mp hξ_mem).1
    have hξA₁ : ξ ∈ A₁ := (Finset.mem_erase.mp hξ_mem).2
    have hξinv0 : ξ⁻¹ ≠ 0 := inv_ne_zero hξ0
    let A_dil : Finset F := A.image (ξ⁻¹ * ·)
    let A₂ : Finset F := A₁.image (ξ⁻¹ * ·)
    have hA₂_sub : A₂ ⊆ A_dil := Finset.image_subset_image hA₁A
    have h1A₂ : (1 : F) ∈ A₂ :=
      Finset.mem_image.mpr ⟨ξ, hξA₁, inv_mul_cancel₀ hξ0⟩
    have hA₂_card : A₂.card = A₁.card := card_image_mul_left A₁ hξinv0
    have hA_dil_card : A_dil.card = A.card := card_image_mul_left A hξinv0
    let A' : Finset F := insert 0 A₂
    have h0A' : (0 : F) ∈ A' := Finset.mem_insert_self 0 A₂
    have h1A' : (1 : F) ∈ A' := Finset.mem_insert_of_mem h1A₂
    have hA₂_sub_A' : A₂ ⊆ A' := Finset.subset_insert 0 A₂
    have hA'_size : (Fintype.card F : ℝ) ^ (δ / 2) ≤ (A'.card : ℝ) := by
      have h1 : A₁.card ≤ A'.card := hA₂_card ▸ Finset.card_le_card hA₂_sub_A'
      exact hA₁_gt.le.trans (Nat.cast_le.mpr h1)
    have hA'_30 : 30 ≤ A'.card := hA₁_30.trans (hA₂_card ▸ Finset.card_le_card hA₂_sub_A')
    have hA'_le_2A : (A'.card : ℝ) ≤ 2 * (A.card : ℝ) := by
      have h1 : A'.card ≤ A₂.card + 1 := Finset.card_insert_le 0 A₂
      have h2 : A₂.card ≤ A_dil.card := Finset.card_le_card hA₂_sub
      have h3 : A'.card ≤ 2 * A.card := by omega
      exact_mod_cast h3
    -- Bound |(A'·A') - (A'·A')|
    let K' : ℝ := 4 * max 1 C₁' * K ^ C₁
    have hK'1 : 1 ≤ K' := by
      have h4 : (1 : ℝ) ≤ 4 * max 1 C₁' := by
        have := le_max_left (1 : ℝ) C₁'
        linarith
      have hKC1 : 1 ≤ K ^ C₁ := Real.one_le_rpow hK1 hC₁_pos.le
      dsimp [K']
      exact one_le_mul_of_one_le_of_one_le h4 hKC1
    have hA'_bound : ((Specs.MainStatement.sumset
        (Specs.MainStatement.prodset A' A')
        ((Specs.MainStatement.prodset A' A').image (-·))).card : ℝ) ≤ K' * (A'.card : ℝ) := by
      set S₁ := Specs.MainStatement.prodset A₁ A₁
      set S₂ := Specs.MainStatement.prodset A₂ A₂
      set S' := Specs.MainStatement.prodset A' A'
      have hS₂_diff_card : (S₂ - S₂).card = (S₁ - S₁).card := by
        have hS₂_eq : S₂ = S₁.image ((ξ⁻¹ * ξ⁻¹) * ·) := prodset_image_mul_left A₁ A₁ ξ⁻¹
        have hdiff_eq : S₂ - S₂ = (S₁ - S₁).image ((ξ⁻¹ * ξ⁻¹) * ·) := by
          rw [← sumset_neg_eq_sub, ← sumset_neg_eq_sub, hS₂_eq]
          ext x
          simp only [Specs.MainStatement.sumset, Finset.mem_image, Finset.mem_product]
          constructor
          · rintro ⟨⟨u, v⟩, ⟨⟨p, hp, rfl⟩, ⟨w, ⟨q, hq, rfl⟩, rfl⟩⟩, rfl⟩
            exact ⟨p - q, ⟨(p, -q), ⟨hp, q, hq, rfl⟩, by ring⟩, by ring⟩
          · rintro ⟨z, ⟨⟨p, w⟩, ⟨hp, q, hq, rfl⟩, rfl⟩, rfl⟩
            exact ⟨((ξ⁻¹ * ξ⁻¹) * p, -((ξ⁻¹ * ξ⁻¹) * q)),
              ⟨⟨p, hp, rfl⟩, ⟨(ξ⁻¹ * ξ⁻¹) * q, ⟨q, hq, rfl⟩, rfl⟩⟩, by ring⟩
        rw [hdiff_eq]
        exact card_image_mul_left (S₁ - S₁) (mul_ne_zero hξinv0 hξinv0)
      have hS'_sub_insert : S' ⊆ insert 0 S₂ := by
        intro x hx
        dsimp [S'] at hx
        rw [Specs.MainStatement.prodset, Finset.mem_image] at hx
        rcases hx with ⟨⟨a, b⟩, hab, rfl⟩
        rw [Finset.mem_product] at hab
        rcases Finset.mem_insert.mp hab.1 with rfl | ha <;>
          rcases Finset.mem_insert.mp hab.2 with rfl | hb
        · simp
        · simp
        · simp
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩)
      have hS'_diff_sub : S' - S' ⊆ (S₂ - S₂) ∪ S₂ ∪ (S₂.image (-·)) ∪ {0} := by
        intro x hx
        rw [Finset.mem_sub] at hx
        rcases hx with ⟨u, hu, v, hv, rfl⟩
        rcases Finset.mem_insert.mp (hS'_sub_insert hu) with rfl | hu₂ <;>
          rcases Finset.mem_insert.mp (hS'_sub_insert hv) with rfl | hv₂
        · simp
        · simp [Finset.mem_union, Finset.mem_image_of_mem _ hv₂]
        · simp [Finset.mem_union, hu₂]
        · simp [Finset.mem_union, Finset.sub_mem_sub hu₂ hv₂]
      have hS₂_ne : S₂.Nonempty := ⟨1, Finset.mem_image.mpr ⟨(1, 1), Finset.mem_product.mpr ⟨h1A₂, h1A₂⟩, by simp⟩⟩
      have hS₂_le_diff : S₂.card ≤ (S₂ - S₂).card := by
        obtain ⟨s₀, hs₀⟩ := hS₂_ne
        have hinj : Function.Injective (fun s : F => s - s₀) := sub_left_injective
        rw [← Finset.card_image_of_injective S₂ hinj]
        exact Finset.card_le_card fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
          exact Finset.sub_mem_sub hs hs₀
      have hS₂_pos : 1 ≤ (S₂ - S₂).card := by
        have : S₂.card ≥ 1 := Finset.card_pos.mpr hS₂_ne
        omega
      have hcard_nat : (S' - S').card ≤ 4 * (S₂ - S₂).card := by
        have h1 := Finset.card_le_card hS'_diff_sub
        have h2 := Finset.card_union_le ((S₂ - S₂) ∪ S₂ ∪ S₂.image (-·)) ({0} : Finset F)
        have h3 := Finset.card_union_le ((S₂ - S₂) ∪ S₂) (S₂.image (-·))
        have h4 := Finset.card_union_le (S₂ - S₂) S₂
        have h5 : (S₂.image (-·)).card ≤ S₂.card := Finset.card_image_le
        have h6 : ({0} : Finset F).card = 1 := Finset.card_singleton 0
        omega
      rw [sumset_neg_eq_sub]
      calc ((S' - S').card : ℝ)
          ≤ 4 * ((S₂ - S₂).card : ℝ) := by exact_mod_cast hcard_nat
        _ = 4 * ((S₁ - S₁).card : ℝ) := by rw [hS₂_diff_card]
        _ ≤ 4 * (C₁' * K ^ C₁ * (A₁.card : ℝ)) := by
            gcongr
            rw [← sumset_neg_eq_sub]
            exact hA₁_bound
        _ ≤ 4 * (max 1 C₁' * K ^ C₁ * (A'.card : ℝ)) := by
            have hA₁_le : (A₁.card : ℝ) ≤ (A'.card : ℝ) := by
              have : A₁.card ≤ A'.card := hA₂_card ▸ Finset.card_le_card hA₂_sub_A'
              exact_mod_cast this
            gcongr
            exact le_max_right 1 C₁'
        _ = K' * (A'.card : ℝ) := by dsimp [K']; ring
    -- Build linear surjection (A')^{k₀} → F and reduce rank to get subfield G ⊇ A'
    have hsurj_A' : HasLinSurj (Specs.CombinatoricsHelpers.evalPolySet F A' (Specs.CombinatoricsHelpers.PolyExpr.var (0 : Fin 1))) ((k₀ - 1) + 1) := by
      rw [evalPolySet_var0, ← hk₀_eq]
      exact build_linear_surjection A' δ hδ0 h0A' hA'_size hA'_30 hF_quarter
    obtain ⟨G, hA'G_poly, hGcard⟩ := hrank F A' K' hK'1 h0A' h1A' hA'_bound
      (by rw [evalPolySet_var0]; exact h0A')
      (by rw [evalPolySet_var0]; exact h1A')
      hsurj_A'
    rw [evalPolySet_var0] at hA'G_poly
    have hA₂G : ∀ a ∈ A₂, a ∈ G := fun a ha => hA'G_poly (hA₂_sub_A' ha)
    have hG_bound : (Nat.card G : ℝ) ≤ K ^ C * (A.card : ℝ) := by
      have h1 : 4 * max 1 C₁' ≤ K ^ (N₂ : ℝ) := by
        calc 4 * max 1 C₁' ≤ max (4 * max 1 C₁') C_poly := le_max_left _ _
          _ ≤ (2 : ℝ) ^ (N₂ : ℝ) := le_two_pow_ceil _
          _ ≤ K ^ (N₂ : ℝ) := Real.rpow_le_rpow (by norm_num) hK (Nat.cast_nonneg N₂)
      have h2 : C_poly ≤ K ^ (N₂ : ℝ) := by
        calc C_poly ≤ max (4 * max 1 C₁') C_poly := le_max_right _ _
          _ ≤ (2 : ℝ) ^ (N₂ : ℝ) := le_two_pow_ceil _
          _ ≤ K ^ (N₂ : ℝ) := Real.rpow_le_rpow (by norm_num) hK (Nat.cast_nonneg N₂)
      have hK'_le : K' ≤ K ^ ((N₂ : ℝ) + C₁) := by
        dsimp [K']
        rw [Real.rpow_add hK_pos]
        gcongr
      have hK'pow : K' ^ C_poly ≤ K ^ (((N₂ : ℝ) + C₁) * C_poly) := by
        calc K' ^ C_poly ≤ (K ^ ((N₂ : ℝ) + C₁)) ^ C_poly :=
              Real.rpow_le_rpow (by positivity) hK'_le hC_poly_pos.le
          _ = K ^ (((N₂ : ℝ) + C₁) * C_poly) := by rw [← Real.rpow_mul hK_pos.le]
      have hCG_le : K ^ C_G ≤ K ^ C :=
        Real.rpow_le_rpow_of_exponent_le hK1 ((le_max_left _ _).trans (le_max_right _ _))
      calc (Nat.card G : ℝ) ≤ C_poly * K' ^ C_poly * (A'.card : ℝ) := hGcard
        _ ≤ K ^ (N₂ : ℝ) * K ^ (((N₂ : ℝ) + C₁) * C_poly) * (2 * (A.card : ℝ)) := by
            gcongr
        _ ≤ K ^ (N₂ : ℝ) * K ^ (((N₂ : ℝ) + C₁) * C_poly) * (K * (A.card : ℝ)) := by
            gcongr
        _ = K ^ (1 + (N₂ : ℝ) + ((N₂ : ℝ) + C₁) * C_poly) * (A.card : ℝ) := by
            rw [Real.rpow_add hK_pos, Real.rpow_add hK_pos, Real.rpow_one]
            ring
        _ = K ^ C_G * (A.card : ℝ) := rfl
        _ ≤ K ^ C * (A.card : ℝ) := by gcongr
    have hdil_sum : ((Specs.MainStatement.sumset A_dil A_dil).card : ℝ) ≤ K * (A_dil.card : ℝ) := by
      rw [sumset_image_mul_left, card_image_mul_left _ hξinv0, hA_dil_card]
      exact hA_sum
    have hdil_prod : ((Specs.MainStatement.prodset A_dil A_dil).card : ℝ) ≤ K * (A_dil.card : ℝ) := by
      rw [prodset_image_mul_left, card_image_mul_left _ (mul_ne_zero hξinv0 hξinv0), hA_dil_card]
      exact hA_prod
    have hA_dil_pos : 0 < A_dil.card := by rw [hA_dil_card]; exact hA_pos
    have hA₂_30 : 30 ≤ A₂.card := hA₂_card ▸ hA₁_30
    have hA₂_size : c₁ * K ^ (-C₁) * (A_dil.card : ℝ) ≤ (A₂.card : ℝ) := by
      rw [hA₂_card, hA_dil_card]
      exact hA₁_size
    obtain ⟨X', hX'_card, hX'_cov⟩ := covering_of_subfield A_dil A₂ G c₁ C₁ K hc₁_pos hK
      hA_dil_pos hA₂_sub hA₂_30 hA₂_size hA₂G hdil_sum hdil_prod
    let X : Finset F := X'.image (ξ * ·)
    refine ⟨G, ξ, X, hξ0, hG_bound, ?_, ?_⟩
    · have hX_card : X.card = X'.card := card_image_mul_left X' hξ0
      have h2c_le : 2 * c₁⁻¹ ^ 2 ≤ K ^ (N₃ : ℝ) := by
        calc 2 * c₁⁻¹ ^ 2 ≤ (2 : ℝ) ^ (N₃ : ℝ) := le_two_pow_ceil _
          _ ≤ K ^ (N₃ : ℝ) := Real.rpow_le_rpow (by norm_num) hK (Nat.cast_nonneg N₃)
      have hCX_le : K ^ C_X ≤ K ^ C :=
        Real.rpow_le_rpow_of_exponent_le hK1 ((le_max_right _ _).trans (le_max_right _ _))
      calc (X.card : ℝ) = (X'.card : ℝ) := by rw [hX_card]
        _ ≤ 2 * c₁⁻¹ ^ 2 * K ^ (2 * C₁ + 2) := hX'_card
        _ ≤ K ^ (N₃ : ℝ) * K ^ (2 * C₁ + 2) := by gcongr
        _ = K ^ C_X := by rw [← Real.rpow_add hK_pos]; dsimp [C_X]; ring_nf
        _ ≤ K ^ C := hCX_le
    · intro a ha
      have ha_dil : ξ⁻¹ * a ∈ A_dil := Finset.mem_image.mpr ⟨a, ha, rfl⟩
      rcases hX'_cov (ξ⁻¹ * a) ha_dil with haG | haX'
      · exact Or.inl ⟨ξ⁻¹ * a, haG, (mul_inv_cancel_left₀ hξ0 a).symm⟩
      · exact Or.inr (Finset.mem_image.mpr ⟨ξ⁻¹ * a, haX', mul_inv_cancel_left₀ hξ0 a⟩)

end Impl.SumProduct.Theorem4_3
