import BktEstimate.Impl.Combinatorics.SumsetFoundations
import BktEstimate.Impl.Combinatorics.BalogSzemerediGowers
import BktEstimate.Impl.Incidence.ProdSetAlgebra
import Mathlib.Tactic
import BktEstimate.Specs.MainStatement

namespace Impl.Incidence.GridMultiplicativeProduct

namespace PaperBalancedProduct

open Specs.MainStatement (prodset)

/-- Apply multiplicative BSG at density at least K⁻³, then Plünnecke
to the two refinements at the common scale H. -/
theorem extract :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧
      ∀ {α : Type} [CommGroup α] [DecidableEq α]
        (U V S : Finset α) (G : Finset (α × α)) (H K : ℝ),
        0 < H → 1 ≤ K → U.Nonempty → V.Nonempty → G ⊆ U ×ˢ V →
        (G.image fun p => p.1 * p.2) ⊆ S →
        (U.card : ℝ) ≤ K * H → (V.card : ℝ) ≤ K * H → (S.card : ℝ) ≤ K * H →
        H ^ 2 ≤ K * (G.card : ℝ) →
        ∃ W ⊆ V, W.Nonempty ∧ c * K ^ (-C) * H ≤ (W.card : ℝ) ∧
          ((prodset W W).card : ℝ) ≤ C * K ^ C * H := by
  obtain ⟨c, D, B, hc, hD, hB, hbsg⟩ :=
    Impl.Combinatorics.BalogSzemerediGowers.balog_szemeredi_gowers_mul
  let M : ℝ := B ^ 2 / c
  let C : ℝ := 9 * D + 10 + M
  have hM : 0 < M := by dsimp [M]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have heC : 9 * D + 10 ≤ C := by dsimp [C]; linarith
  have hMC : M ≤ C := by dsimp [C]; linarith
  refine ⟨c, C, hc, hC, ?_⟩
  intro α _ _ U V S G H K hH hK hU hV hgrid hlabels hUmax hVmax hSmax hdensity
  let u : ℝ := U.card
  let v : ℝ := V.card
  let g : ℝ := G.card
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hu : 0 < u := Nat.cast_pos.mpr hU.card_pos
  have hv : 0 < v := Nat.cast_pos.mpr hV.card_pos
  have huv : 0 < u * v := mul_pos hu hv
  have hg : g ≤ u * v := by
    have hnat : G.card ≤ U.card * V.card := by
      simpa only [Finset.card_product] using Finset.card_le_card hgrid
    dsimp only [g, u, v]
    exact_mod_cast hnat
  change H^2 ≤ K * g at hdensity
  change u ≤ K * H at hUmax
  change v ≤ K * H at hVmax
  have hHuv := hdensity.trans (mul_le_mul_of_nonneg_left hg hKpos.le)
  have hminU : H ≤ K^2 * u := by
    apply (mul_le_mul_right hH).mp
    calc
      H * H ≤ K * (u * v) := by simpa only [sq] using hHuv
      _ ≤ K * (u * (K * H)) := by gcongr
      _ = (K^2 * u) * H := by ring
  have hminV : H ≤ K^2 * v := by
    apply (mul_le_mul_right hH).mp
    calc
      H * H ≤ K * (u * v) := by simpa only [sq] using hHuv
      _ ≤ K * ((K * H) * v) := by gcongr
      _ = (K^2 * v) * H := by ring
  have hK3 : 1 ≤ K ^ (3 : ℕ) := one_le_pow₀ hK
  have hd : u * v / (K ^ (3 : ℕ)) ≤ g := by
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      u * v ≤ (K * H) * (K * H) := mul_le_mul hUmax hVmax hv.le (by positivity)
      _ = K^2 * H^2 := by ring
      _ ≤ K^2 * (K*g) := mul_le_mul_of_nonneg_left hdensity (sq_nonneg _)
      _ = g * K^3 := by ring
  obtain ⟨A, _, W, hWV, hA, hW, hAsize, hWsize, hmix⟩ :=
    hbsg U V G (K ^ (3 : ℕ)) hgrid hU hV hK3 hd
  have hpow (d : ℝ) : (K ^ (3 : ℕ)) ^ d = K ^ (3 * d) := by
    rw [← Real.rpow_natCast K 3, ← Real.rpow_mul hKpos.le]
    norm_num
  have hlow (x : ℝ) (hx : H ≤ K^2 * x) :
      c * K ^ (-(3 * D + 2)) * H ≤ c * (K ^ (3 : ℕ)) ^ (-D) * x := calc
    _ ≤ c * K ^ (-(3 * D + 2)) * (K ^ (2 : ℕ) * x) :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    _ = c * (K ^ (-(3 * D + 2)) * K ^ (2 : ℝ)) * x := by rw [Real.rpow_two]; ring
    _ = _ := by rw [← Real.rpow_add hKpos, hpow]; congr 2; ring
  have hAmin := (hlow u hminU).trans hAsize
  have hWmin := (hlow v hminV).trans hWsize
  refine ⟨W, hWV, hW, ?_, ?_⟩
  · refine le_trans ?_ hWmin
    apply mul_le_mul_of_nonneg_right _ hH.le
    apply mul_le_mul_of_nonneg_left _ hc.le
    apply Real.rpow_le_rpow_of_exponent_le hK
    linarith
  · let a : ℝ := A.card
    let t : ℝ := (G.image fun p => p.1 * p.2).card
    have ha : 0 < a := Nat.cast_pos.mpr hA.card_pos
    have ht : 0 ≤ t := Nat.cast_nonneg _
    have htmax : t ≤ K * H := (Nat.cast_le.mpr (Finset.card_le_card hlabels)).trans hSmax
    have hratio : t^3 / (u * v) ≤ K^4 * H := by
      apply (div_le_iff₀ huv).mpr
      calc
        t^3 ≤ (K*H)^3 := pow_le_pow_left₀ ht htmax 3
        _ = (K^3 * H) * H^2 := by ring
        _ ≤ (K^3 * H) * (K * (u*v)) :=
          mul_le_mul_of_nonneg_left hHuv (by positivity)
        _ = K^4 * H * (u*v) := by ring
    let p : ℝ := B * K ^ (3*D + 4) * H
    have hmix' : ((prodset A W).card : ℝ) ≤ p := calc
      _ ≤ (B * (K ^ (3 : ℕ)) ^ D) * (t^3 / (u*v)) := by
        simpa only [mul_div_assoc] using hmix
      _ ≤ (B * (K ^ (3 : ℕ)) ^ D) * (K ^ (4 : ℕ) * H) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = p := by
        dsimp only [p]
        rw [hpow, ← Real.rpow_natCast K 4, Real.rpow_add hKpos]
        ring
    let m : ℝ := c * K ^ (-(3*D + 2)) * H
    have hm : 0 < m := by dsimp [m]; positivity
    have hgrowth : ((prodset A W).card : ℝ) ≤ (p/a)*a := by
      rwa [div_mul_cancel₀ _ ha.ne']
    have hpr := Impl.Combinatorics.SumsetFoundations.plunnecke_ruzsa_mul A W (p/a) hA hW hgrowth 2 0
    rw [Impl.Incidence.ProdSetAlgebra.iterProd_two_prodset, Nat.add_zero] at hpr
    have hcomb : (K ^ (3*D + 4)) ^ (2 : ℕ) * K ^ (3*D + 2) = K ^ (9*D + 10) := by
      rw [sq, ← Real.rpow_add hKpos, ← Real.rpow_add hKpos]
      congr 1
      ring
    calc
      ((prodset W W).card : ℝ) ≤ (p/a)^2 * a := hpr
      _ = p^2 / a := by field_simp [ha.ne']; ring
      _ ≤ p^2 / m := div_le_div_of_nonneg_left (sq_nonneg p) hm hAmin
      _ = M * K ^ (9*D + 10) * H := by
        dsimp only [m, p, M]
        rw [Real.rpow_neg hKpos.le, ← hcomb]
        field_simp [hc.ne', hH.ne', (Real.rpow_pos_of_pos hKpos (3*D+2)).ne']
        ring
      _ ≤ C * K ^ C * H := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hMC (Real.rpow_le_rpow_of_exponent_le hK heC)
            (Real.rpow_nonneg hKpos.le _) hC.le) hH.le

end PaperBalancedProduct

open Finset Specs.MainStatement

/-- Addition by a common origin in both summands translates their sumset. -/
theorem sumset_card_le_of_subset_shift {F : Type*} [AddCommGroup F] [DecidableEq F]
    (A X : Finset F) (x₀ : F) (hX : X ⊆ A.image (fun x => x - x₀)) :
    (sumset X X).card ≤ (sumset A A).card := by
  apply card_le_card_of_injOn (fun z : F => z + (x₀ + x₀))
  · intro z hz
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp hz
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (hX (mem_product.mp hxy).1)
    obtain ⟨b, hb, rfl⟩ := mem_image.mp (hX (mem_product.mp hxy).2)
    exact mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha,hb⟩, by dsimp; abel⟩
  · intro a _ b _ h
    exact add_right_cancel h

/-- Translate the second endpoint of every edge of the slice at x₀. -/
theorem translate_slice {F : Type*} [CommRing F] [DecidableEq F]
    (A B D : Finset F) (x₀ : F) :
    let E := (B ×ˢ D).filter fun p =>
      p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ (1 - p.1) * x₀ + p.1 * p.2 ∈ A ∧ p.2 ≠ x₀
    ∃ G : Finset (F × F), G.card = E.card ∧
      G ⊆ B ×ˢ (D.image fun x => x - x₀) ∧
      (∀ p ∈ G, p.1 ≠ 0 ∧ p.2 ≠ 0) ∧
      (G.image fun p => p.1 * p.2) ⊆ (A.image fun x => x - x₀) := by
  intro E
  let f (p : F × F) := (p.1, p.2 - x₀)
  refine ⟨E.image f, card_image_of_injective _ ?_, ?_, ?_, ?_⟩
  · rintro ⟨a,b⟩ ⟨c,d⟩ h
    change (a, b - x₀) = (c, d - x₀) at h
    simp only [Prod.mk.injEq, sub_left_inj] at h ⊢
    exact h
  · intro p hp
    obtain ⟨⟨t,x⟩, htx, rfl⟩ := mem_image.mp hp
    obtain ⟨ht,hx⟩ := mem_product.mp (mem_filter.mp htx).1
    exact mem_product.mpr ⟨ht,mem_image.mpr ⟨x,hx,rfl⟩⟩
  · intro p hp
    obtain ⟨⟨t,x⟩, htx, rfl⟩ := mem_image.mp hp
    exact ⟨(mem_filter.mp htx).2.1, sub_ne_zero.mpr (mem_filter.mp htx).2.2.2.2⟩
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨⟨t,x⟩, htx, rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨(1-t)*x₀+t*x, (mem_filter.mp htx).2.2.2.1, by dsimp [f]; ring⟩

private def liftNZ {F : Type*} [Field F] [DecidableEq F] (z : F) : Fˣ :=
  if hz : z = 0 then 1 else Units.mk0 z hz

private theorem val_liftNZ {F : Type*} [Field F] [DecidableEq F] {z : F} (hz : z ≠ 0) :
    ((liftNZ z : Fˣ) : F) = z := by simp [liftNZ, hz]

private theorem cast_prodset_card_le {F : Type*} [Field F] [DecidableEq F] (W : Finset Fˣ) :
    (prodset (W.image (fun x : Fˣ => (x : F))) (W.image (fun x : Fˣ => (x : F)))).card ≤
      (prodset W W).card := by
  refine (card_le_card (t := (prodset W W).image (fun x : Fˣ => (x : F))) ?_).trans card_image_le
  intro z hz
  obtain ⟨⟨x,y⟩, hp, rfl⟩ := mem_image.mp hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp (mem_product.mp hp).1
  obtain ⟨b,hb,rfl⟩ := mem_image.mp (mem_product.mp hp).2
  exact mem_image.mpr ⟨a*b, mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha,hb⟩,rfl⟩,rfl⟩

/-- BKT, proof of Theorem 6.2 following (18). Both growth bounds hold on
the same nonzero subset of the translated horizontal coordinates. -/
theorem extract_translated :
  ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧
    ∀ (q : ℕ) [Fact q.Prime] (A Aadd B : Finset (ZMod q))
      (x₀ : ZMod q) (H K : ℝ),
      Aadd ⊆ A → x₀ ∈ A → 0 < H → 1 ≤ K →
      (A.card : ℝ) ≤ K * H → (B.card : ℝ) ≤ K * H →
      H ^ 2 ≤ K * (((B ×ˢ Aadd).filter fun p =>
        p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ (1 - p.1) * x₀ + p.1 * p.2 ∈ A ∧ p.2 ≠ x₀).card : ℝ) →
      ∃ W ⊆ Aadd.image (fun x => x - x₀), W.Nonempty ∧ 0 ∉ W ∧
        c * K ^ (-C) * H ≤ (W.card : ℝ) ∧
        ((Specs.MainStatement.prodset W W).card : ℝ) ≤ C * K ^ C * H ∧
        ((Specs.MainStatement.sumset W W).card : ℝ) ≤ ((Specs.MainStatement.sumset Aadd Aadd).card : ℝ) := by
  obtain ⟨c, C, hc, hC, hextract⟩ := PaperBalancedProduct.extract
  refine ⟨c,C,hc,hC,?_⟩
  intro q hq A Aadd B x₀ H K hsub _ hH hK hA hB hE
  obtain ⟨G,hcard,hUV,hnz,hS⟩ := translate_slice A B Aadd x₀
  rw [← hcard] at hE
  -- Translation lets the slice be lifted to the unit group without losing edges.
  let D := Aadd.image fun x => x - x₀
  let S := A.image fun x => x - x₀
  let lift (T : Finset (ZMod q)) := (T.erase 0).image liftNZ
  let f (p : ZMod q × ZMod q) := (liftNZ p.1, liftNZ p.2)
  let G' := G.image f
  have hcard' : G'.card = G.card := by
    apply card_image_iff.mpr
    intro p hp r hr hpr
    obtain ⟨hp₁,hp₂⟩ := hnz p hp
    obtain ⟨hr₁,hr₂⟩ := hnz r hr
    change (liftNZ p.1, liftNZ p.2) = (liftNZ r.1, liftNZ r.2) at hpr
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hpr
    apply Prod.ext
    · simpa only [val_liftNZ hp₁, val_liftNZ hr₁] using congrArg (fun u : (ZMod q)ˣ => (u : ZMod q)) h₁
    · simpa only [val_liftNZ hp₂, val_liftNZ hr₂] using congrArg (fun u : (ZMod q)ˣ => (u : ZMod q)) h₂
  have hG' : G' ⊆ lift B ×ˢ lift D := by
    intro p hp
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp (hUV hr)
    obtain ⟨hr₁,hr₂⟩ := hnz r hr
    exact mem_product.mpr ⟨mem_image.mpr ⟨_,mem_erase.mpr ⟨hr₁,h₁⟩,rfl⟩,
      mem_image.mpr ⟨_,mem_erase.mpr ⟨hr₂,h₂⟩,rfl⟩⟩
  have hS' : (G'.image fun p => p.1 * p.2) ⊆ lift S := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
    obtain ⟨hr₁,hr₂⟩ := hnz r hr
    have hrp := mul_ne_zero hr₁ hr₂
    refine mem_image.mpr ⟨r.1 * r.2, mem_erase.mpr ⟨hrp,hS (mem_image.mpr ⟨r,hr,rfl⟩)⟩,?_⟩
    apply Units.ext
    change ((liftNZ (r.1*r.2) : (ZMod q)ˣ) : ZMod q) =
      ((liftNZ r.1 : (ZMod q)ˣ) : ZMod q) * ((liftNZ r.2 : (ZMod q)ˣ) : ZMod q)
    rw [val_liftNZ hrp, val_liftNZ hr₁, val_liftNZ hr₂]
  have hL (T : Finset (ZMod q)) : (lift T).card ≤ T.card :=
    card_image_le.trans (card_le_card (erase_subset _ _))
  have hUb : ((lift B).card : ℝ) ≤ K*H := (Nat.cast_le.mpr (hL B)).trans hB
  have hVb : ((lift D).card : ℝ) ≤ K*H := (Nat.cast_le.mpr ((hL D).trans
    (card_image_le.trans (card_le_card hsub)))).trans hA
  have hSb : ((lift S).card : ℝ) ≤ K*H :=
    (Nat.cast_le.mpr ((hL S).trans card_image_le)).trans hA
  have hpos : (0 : ℝ) < G.card := pos_of_mul_pos_right ((sq_pos_of_pos hH).trans_le hE) (by linarith)
  have hne : G'.Nonempty := card_pos.mp (by rw [hcard']; exact_mod_cast hpos)
  obtain ⟨p,hp⟩ := hne
  obtain ⟨h₁,h₂⟩ := mem_product.mp (hG' hp)
  obtain ⟨W,hWsub,hW,hWsize,hWW⟩ := hextract (lift B) (lift D) (lift S) G' H K hH hK
    ⟨_,h₁⟩ ⟨_,h₂⟩ hG' hS' hUb hVb hSb (by simpa only [hcard'] using hE)
  -- The field image retains cardinality and stays in the translated coordinates.
  let X := W.image fun z : (ZMod q)ˣ => (z : ZMod q)
  have hXD : X ⊆ D := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp (hWsub hz)
    obtain ⟨hd₀,hdD⟩ := mem_erase.mp hd
    simpa only [val_liftNZ hd₀] using hdD
  refine ⟨X,hXD,hW.image _,?_,?_,?_,?_⟩
  · intro hx
    obtain ⟨z,hz,hz0⟩ := mem_image.mp hx
    exact Units.ne_zero z hz0
  · have hXcard : X.card = W.card := card_image_of_injective _ (fun _ _ h => Units.ext h)
    simpa only [hXcard] using hWsize
  · exact (Nat.cast_le.mpr (cast_prodset_card_le W)).trans hWW
  · exact Nat.cast_le.mpr (sumset_card_le_of_subset_shift Aadd X x₀ hXD)

end Impl.Incidence.GridMultiplicativeProduct
