/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
module

public import LeanK6.Rigidity.SphereComparisons.DualAction

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1450000
set_option synthInstance.maxSize 6300
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5500

open Module
open scoped Matrix

noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct LeanK6.PeriodMaps.InvariantIntegral
namespace LeanK6.ColoredSpheres.Braid.RibbonOperators
universe u v w
variable {k : Type u} {J : Type v} {I : Type w} [Field k] [Ring J] [HopfAlgebra k J]
  (C D : I → Label k J)
  (f : ∀ i, (C i).X ≃ₗ[k] (D i).X)

theorem sameTagPhysicalWord_push_block (Q : List I) (i j : I)
    (v : (C i).X ⊗[k] (C j).X) (z : (wordOf C Q).X) :
    wordOf_pointwiseTransport C D f (i :: j :: Q)
      (TensorProduct.assoc k (C i).X (C j).X (wordOf C Q).X (v ⊗ₜ[k] z)) =
    TensorProduct.assoc k (D i).X (D j).X (wordOf D Q).X
      (TensorProduct.map (f i).toLinearMap (f j).toLinearMap v
        ⊗ₜ[k] wordOf_pointwiseTransport C D f Q z) := by
  induction v using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  | tmul a b =>
      have h : TensorProduct.assoc k (C i).X (C j).X (wordOf C Q).X
          ((a ⊗ₜ[k] b) ⊗ₜ[k] z) = a ⊗ₜ[k] (b ⊗ₜ[k] z) :=
        TensorProduct.assoc_tmul (R := k) a b z
      rw [h]
      calc
        _ = f i a ⊗ₜ[k] wordOf_pointwiseTransport C D f (j :: Q) (b ⊗ₜ[k] z) :=
          wordOf_pointwiseTransport_cons_read C D f i (j :: Q) a (b ⊗ₜ[k] z)
        _ = f i a ⊗ₜ[k] (f j b ⊗ₜ[k] wordOf_pointwiseTransport C D f Q z) :=
          congrArg (fun r : (wordOf D (j :: Q)).X => f i a ⊗ₜ[k] r)
            (wordOf_pointwiseTransport_cons_read C D f j Q b z)
        _ = _ := rfl

theorem sameTagPhysicalFront_assoc_tmul (C₀ : I → Label k J) (T : Crossing k J)
    (Q : List I) (i j : I) (v : (C₀ i).X ⊗[k] (C₀ j).X) (z : (wordOf C₀ Q).X) :
    front C₀ T i j Q
        (TensorProduct.assoc k (C₀ i).X (C₀ j).X (wordOf C₀ Q).X (v ⊗ₜ[k] z)) =
      TensorProduct.assoc k (C₀ j).X (C₀ i).X (wordOf C₀ Q).X
        (T.block (C₀ i).act (C₀ j).act v ⊗ₜ[k] z) := by
  let A := TensorProduct.assoc k (C₀ i).X (C₀ j).X (wordOf C₀ Q).X
  let B := TensorProduct.assoc k (C₀ j).X (C₀ i).X (wordOf C₀ Q).X
  let K := T.block (C₀ i).act (C₀ j).act
  let R := LinearEquiv.rTensor (wordOf C₀ Q).X K
  change B (R (A.symm (A (v ⊗ₜ[k] z)))) = B (K v ⊗ₜ[k] z)
  rw [LinearEquiv.symm_apply_apply] <;> rfl

theorem sameTagPhysicalWord_front (T : Crossing k J)
    (hf : ∀ i, LeanK6.PeriodMaps.InvariantIntegral.Equivariant (C i).act (D i).act (f i).toLinearMap)
    (Q : List I) (i j : I) (y : (wordOf C (i :: j :: Q)).X) :
    wordOf_pointwiseTransport C D f (j :: i :: Q) (front C T i j Q y) =
      front D T i j Q (wordOf_pointwiseTransport C D f (i :: j :: Q) y) := by
  obtain ⟨t, rfl⟩ := (TensorProduct.assoc k (C i).X (C j).X (wordOf C Q).X).surjective y
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v z =>
      let w := wordOf_pointwiseTransport C D f Q z
      let B := TensorProduct.assoc k (D j).X (D i).X (wordOf D Q).X
      let M := TensorProduct.map (f i).toLinearMap (f j).toLinearMap
      let N := TensorProduct.map (f j).toLinearMap (f i).toLinearMap
      rw [sameTagPhysicalFront_assoc_tmul C T Q i j v z]
      calc
        _ = B (N (T.block (C i).act (C j).act v) ⊗ₜ[k] w) :=
          sameTagPhysicalWord_push_block C D f Q j i (T.block (C i).act (C j).act v) z
        _ = B (T.block (D i).act (D j).act (M v) ⊗ₜ[k] w) :=
          congrArg (fun u : (D j).X ⊗[k] (D i).X => B (u ⊗ₜ[k] w))
            (T.natural (C i).act (D i).act (C j).act (D j).act
              (f i).toLinearMap (f j).toLinearMap (hf i) (hf j) v).symm
        _ = front D T i j Q
              (TensorProduct.assoc k (D i).X (D j).X (wordOf D Q).X (M v ⊗ₜ[k] w)) :=
          (sameTagPhysicalFront_assoc_tmul D T Q i j (M v) w).symm
        _ = _ :=
          congrArg (front D T i j Q)
            (sameTagPhysicalWord_push_block C D f Q i j v z).symm

open DiskBraids

theorem sameTagPhysicalWord_edge_pos (T : Crossing k J)
    (hf : ∀ i, LeanK6.PeriodMaps.InvariantIntegral.Equivariant (C i).act (D i).act (f i).toLinearMap)
    (P Q : List I) (i j : I) (z : (wordOf C (P ++ i :: j :: Q)).X) :
    wordOf_pointwiseTransport C D f (P ++ j :: i :: Q)
      (changeOf C (exchange_pos P i j Q) (edge C T P.length (P ++ i :: j :: Q) z)) =
    changeOf D (exchange_pos P i j Q)
      (edge D T P.length (P ++ i :: j :: Q)
        (wordOf_pointwiseTransport C D f (P ++ i :: j :: Q) z)) := by
  let EC := (edge C T P.length (P ++ i :: j :: Q)).trans
    (changeOf C (exchange_pos P i j Q))
  let ED := (edge D T P.length (P ++ i :: j :: Q)).trans
    (changeOf D (exchange_pos P i j Q))
  let F := wordOf_pointwiseTransport C D f
  have hm : (F (P ++ j :: i :: Q)).toLinearMap.comp EC.toLinearMap =
      ED.toLinearMap.comp (F (P ++ i :: j :: Q)).toLinearMap := by
    apply join_ext C P (i :: j :: Q)
    intro x y
    change F (P ++ j :: i :: Q) (EC (joinOf C P (i :: j :: Q) (x ⊗ₜ[k] y))) =
      ED (F (P ++ i :: j :: Q) (joinOf C P (i :: j :: Q) (x ⊗ₜ[k] y)))
    calc
      _ = F (P ++ j :: i :: Q)
          (joinOf C P (j :: i :: Q) (x ⊗ₜ[k] front C T i j Q y)) :=
        congrArg (F (P ++ j :: i :: Q)) (edge_prefix_join_read C T P Q i j x y)
      _ = joinOf D P (j :: i :: Q) (F P x ⊗ₜ[k] F (j :: i :: Q) (front C T i j Q y)) :=
        pointwiseTransport_join C D f P (j :: i :: Q) x (front C T i j Q y)
      _ = joinOf D P (j :: i :: Q) (F P x ⊗ₜ[k] front D T i j Q (F (i :: j :: Q) y)) :=
        congrArg (fun w : (wordOf D (j :: i :: Q)).X =>
            joinOf D P (j :: i :: Q) (F P x ⊗ₜ[k] w))
          (sameTagPhysicalWord_front C D f T hf Q i j y)
      _ = ED (joinOf D P (i :: j :: Q) (F P x ⊗ₜ[k] F (i :: j :: Q) y)) :=
        (edge_prefix_join_read D T P Q i j (F P x) (F (i :: j :: Q) y)).symm
      _ = _ := congrArg ED (pointwiseTransport_join C D f P (i :: j :: Q) x y).symm
  exact LinearMap.congr_fun hm z
end LeanK6.ColoredSpheres.Braid.RibbonOperators
end

noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral
namespace LeanK6.ColoredSpheres.Braid.RibbonOperators
open DiskBraids

universe u v
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]
  {n : ℕ} {d : Fin n → ℕ}
  (e : J ≃ₐ[k] SplitAlg k d)
  (hs : Function.Involutive (antipode k (A := J)))
  (T : Crossing k J)

local notation "RAW" => (dualSimpleLabel ∘ letter e)
local notation "PHYS" => (chosenPhysicalDualFamily e hs)
local notation "COLOR" => (dualColorEquiv e hs)
local notation "PW" => (wordOf_pointwiseTransport RAW PHYS COLOR)

theorem physicalReverseEdge_raw_read
    (P Q : List (Fin n)) (i j : Fin n)
    (x : (wordOf RAW (P ++ i :: j :: Q).reverse).X) :
    PW (P ++ j :: i :: Q).reverse
      (literalTaggedReverseEdge RAW T hs P Q i j x) =
    literalTaggedReverseEdge PHYS T hs P Q i j
      (PW (P ++ i :: j :: Q).reverse x) := by
  let p := P ++ i :: j :: Q
  let q := P ++ j :: i :: Q
  let p' := Q.reverse ++ j :: i :: P.reverse
  let q' := Q.reverse ++ i :: j :: P.reverse
  let hin : p.reverse = p' := literalReverseExchangeLeft P Q i j
  let hout : q.reverse = q' := literalReverseExchangeLeft P Q j i
  let T' := T.reverse hs
  let A := literalTaggedEdge RAW T' Q.reverse P.reverse j i
  let B := literalTaggedEdge PHYS T' Q.reverse P.reverse j i
  let x' := changeOf RAW hin x
  change PW q.reverse (changeOf RAW hout.symm (A x')) =
    changeOf PHYS hout.symm (B (changeOf PHYS hin (PW p.reverse x)))
  calc
    _ = changeOf PHYS hout.symm (PW q' (A x')) :=
      pointwiseTransport_change RAW PHYS COLOR hout.symm (A x')
    _ = changeOf PHYS hout.symm (B (PW p' x')) := by
      apply congrArg (changeOf PHYS hout.symm)
      exact sameTagPhysicalWord_edge_pos RAW PHYS COLOR T'
        (dualColorEquiv_equiv e hs)
        Q.reverse P.reverse j i x'
    _ = _ := by
      exact congrArg (fun u => changeOf PHYS hout.symm (B u))
        (pointwiseTransport_change RAW PHYS COLOR hin x)

end LeanK6.ColoredSpheres.Braid.RibbonOperators
end

noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral
namespace LeanK6.ColoredSpheres.Braid.RibbonOperators
open DiskBraids
universe u v
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]
  {n : ℕ} {d : Fin n → ℕ}
  (e : J ≃ₐ[k] SplitAlg k d)
  (hs : Function.Involutive (antipode k (A := J)))
  (T : Crossing k J)

local notation "C₀" => (dualSimpleLabel ∘ letter e)
local notation "C₁" => (chosenPhysicalDualFamily e hs)
local notation "Fc" => (dualColorEquiv e hs)
local notation "F" => (wordOf_pointwiseTransport C₀ C₁ Fc)
local notation "K₀" => (reverseDualWordCarrier (letter e))

theorem literalEval_after_tagged_move
    {V W X Y X' Y' : Type*}
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup X'] [Module k X'] [AddCommGroup Y'] [Module k Y']
    (Up : Dual k V ≃ₗ[k] X) (Uq : Dual k W ≃ₗ[k] Y)
    (Fp : X ≃ₗ[k] X') (Fq : Y ≃ₗ[k] Y')
    (E : V ≃ₗ[k] W) (Rraw : X ≃ₗ[k] Y) (Rphysical : X' ≃ₗ[k] Y')
    (hR : ∀ x, Fq (Rraw x) = Rphysical (Fp x))
    (hD : ∀ x, Uq.symm (Rraw x) = (Up.symm x).comp E.symm.toLinearMap)
    (x : X') (y : W) :
    (Uq.trans Fq).symm (Rphysical x) y = (Up.trans Fp).symm x (E.symm y) := by
  obtain ⟨z, rfl⟩ := Fp.surjective x
  rw [← hR z]
  change Uq.symm (Fq.symm (Fq (Rraw z))) y =
    Up.symm (Fp.symm (Fp z)) (E.symm y)
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, hD] <;> rfl

theorem physicalLiteralCap_tagged_eval
    (P Q : List (Fin n)) (i j : Fin n)
    (x : (wordOf C₁ (P ++ i :: j :: Q).reverse).X)
    (y : (word e (P ++ j :: i :: Q)).X) :
    let p := P ++ i :: j :: Q
    let q := P ++ j :: i :: Q
    let E₀ := literalTaggedEdge (letter e) T P Q i j
    let R₁ := literalTaggedReverseEdge C₁ T hs P Q i j
    physicalWordEval e hs q ((R₁ x) ⊗ₜ[k] y) =
      physicalWordEval e hs p (x ⊗ₜ[k] E₀.symm y) := by
  let p := P ++ i :: j :: Q
  let q := P ++ j :: i :: Q
  let E₀ := literalTaggedEdge (letter e) T P Q i j
  let R₀ := literalTaggedReverseEdge C₀ T hs P Q i j
  let R₁ := literalTaggedReverseEdge C₁ T hs P Q i j
  change physicalWordEval e hs q ((R₁ x) ⊗ₜ[k] y) =
    physicalWordEval e hs p (x ⊗ₜ[k] E₀.symm y)
  have hD (z : (wordOf C₀ p.reverse).X) :
      (K₀ q).symm (R₀ z) = ((K₀ p).symm z).comp E₀.symm.toLinearMap :=
    sameRawGeneratorCovariance_actual (letter e) T hs P Q i j z
  have hR := physicalReverseEdge_raw_read e hs T P Q i j
  rw [physicalWordEval_eq_lift_inverse_Ambient,
      physicalWordEval_eq_lift_inverse_Ambient,
      TensorProduct.lift.tmul, TensorProduct.lift.tmul]
  exact literalEval_after_tagged_move
    (K₀ p) (K₀ q) (F p.reverse) (F q.reverse)
    E₀ R₀ R₁ hR hD x y

section
universe w
variable {I : Type w}

theorem literalTaggedEdge_equiv
    (C : I → Label k J) (T : Crossing k J)
    (P Q : List I) (i j : I) :
    LeanK6.PeriodMaps.InvariantIntegral.Equivariant (wordOf C (P ++ i :: j :: Q)).act
      (wordOf C (P ++ j :: i :: Q)).act
      (literalTaggedEdge C T P Q i j).toLinearMap := by
  exact equivariant_trans _ _
    (Walk.equiv (edge_walk (C := C) (T := T) P.length (P ++ i :: j :: Q)))
    (change_eq C (exchange_pos P i j Q))

theorem literalTaggedReverseEdge_equiv
    (C : I → Label k J) (T : Crossing k J)
    (hs : Function.Involutive (antipode k (A := J)))
    (P Q : List I) (i j : I) :
    LeanK6.PeriodMaps.InvariantIntegral.Equivariant (wordOf C (P ++ i :: j :: Q).reverse).act
      (wordOf C (P ++ j :: i :: Q).reverse).act
      (literalTaggedReverseEdge C T hs P Q i j).toLinearMap := by
  exact equivariant_trans _ _
    (equivariant_trans _ _
      (change_eq C (literalReverseExchangeLeft P Q i j))
      (literalTaggedEdge_equiv C (T.reverse hs) Q.reverse P.reverse j i))
    (change_eq C (literalReverseExchangeLeft P Q j i).symm)

def literalTaggedEdge_onInv
    (C : I → Label k J) (T : Crossing k J)
    (P Q : List I) (i j : I) :
    invSpace (wordOf C (P ++ i :: j :: Q)).act ≃ₗ[k]
      invSpace (wordOf C (P ++ j :: i :: Q)).act :=
  onInvEquiv _ _ (literalTaggedEdge C T P Q i j)
    (literalTaggedEdge_equiv C T P Q i j)

def literalTaggedReverseEdge_onInv
    (C : I → Label k J) (T : Crossing k J)
    (hs : Function.Involutive (antipode k (A := J)))
    (P Q : List I) (i j : I) :
    invSpace (wordOf C (P ++ i :: j :: Q).reverse).act ≃ₗ[k]
      invSpace (wordOf C (P ++ j :: i :: Q).reverse).act :=
  onInvEquiv _ _ (literalTaggedReverseEdge C T hs P Q i j)
    (literalTaggedReverseEdge_equiv C T hs P Q i j)
end

open LeanK6.TraceBounds.AntipodeTrace

def dualInvariantWordEquiv (E : Integral k J) (p : List (Fin n)) :
    Dual k (invSpace (word e p).act) ≃ₗ[k]
      invSpace (wordOf (chosenPhysicalDualFamily e hs) p.reverse).act :=
  (originalSplitDualInvSpaceEquiv_sameHaar E (word e p).act e).trans
    (onInvEquiv _ _ (dualWordAmbientEquiv e hs p) (dualWordAmbientEquiv_equiv e hs p))

theorem dualInvariantWordEquiv_evaluation_sameIntegral
    (E : Integral k J) (p : List (Fin n))
    (ℓ : Dual k (invSpace (word e p).act)) (x : (word e p).X) :
    physicalWordEval e hs p
        ((dualInvariantWordEquiv e hs E p ℓ).val ⊗ₜ[k] x) =
      ℓ (P E (word e p).act x) := by
  let K := dualWordAmbientEquiv e hs p
  have hval : (dualInvariantWordEquiv e hs E p ℓ).val =
      K (ℓ.comp (P E (word e p).act)) := by
    change K ((originalSplitDualInvSpaceEquiv_sameHaar E (word e p).act e ℓ).val) = _
    rw [originalSplitDualInvSpaceEquiv_sameHaar_apply]
  rw [physicalWordEval_eq_lift_inverse_Ambient, TensorProduct.lift.tmul]
  change K.symm ((dualInvariantWordEquiv e hs E p ℓ).val) x = _
  rw [hval, LinearEquiv.symm_apply_apply] <;> rfl

theorem dualInvariantWordEquiv_evaluation_on_same_invariants
    (E : Integral k J) (p : List (Fin n))
    (ℓ : Dual k (invSpace (word e p).act)) (x : invSpace (word e p).act) :
    physicalWordEval e hs p
        ((dualInvariantWordEquiv e hs E p ℓ).val ⊗ₜ[k] x.val) = ℓ x := by
  rw [dualInvariantWordEquiv_evaluation_sameIntegral, P_inv]

theorem dualInvariantWordEquiv_tagged_contragredient
    (H : Integral k J) (P Q : List (Fin n)) (i j : Fin n)
    (ℓ : Dual k (invSpace (word e (P ++ i :: j :: Q)).act)) :
    let p := P ++ i :: j :: Q
    let q := P ++ j :: i :: Q
    let U := literalTaggedEdge_onInv (letter e) T P Q i j
    let V := literalTaggedReverseEdge_onInv C₁ T hs P Q i j
    V (dualInvariantWordEquiv e hs H p ℓ) =
      dualInvariantWordEquiv e hs H q (ℓ.comp U.symm.toLinearMap) := by
  let p := P ++ i :: j :: Q
  let q := P ++ j :: i :: Q
  let U := literalTaggedEdge_onInv (letter e) T P Q i j
  let V := literalTaggedReverseEdge_onInv C₁ T hs P Q i j
  let z := dualInvariantWordEquiv e hs H p ℓ
  let β := (dualInvariantWordEquiv e hs H q).symm (V z)
  change V z = dualInvariantWordEquiv e hs H q (ℓ.comp U.symm.toLinearMap)
  apply (dualInvariantWordEquiv e hs H q).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  apply LinearMap.ext
  intro y
  change β y = ℓ (U.symm y)
  have hz : dualInvariantWordEquiv e hs H q β = V z :=
    (dualInvariantWordEquiv e hs H q).apply_symm_apply (V z)
  have hcov :
      physicalWordEval e hs q ((V z).val ⊗ₜ[k] y.val) =
        physicalWordEval e hs p (z.val ⊗ₜ[k] (U.symm y).val) := by
    change physicalWordEval e hs q
          (literalTaggedReverseEdge C₁ T hs P Q i j z.val ⊗ₜ[k] y.val) =
      physicalWordEval e hs p
          (z.val ⊗ₜ[k] (literalTaggedEdge (letter e) T P Q i j).symm y.val)
    exact physicalLiteralCap_tagged_eval e hs T P Q i j z.val y.val
  calc
    _ = physicalWordEval e hs q
          ((dualInvariantWordEquiv e hs H q β).val ⊗ₜ[k] y.val) :=
      (dualInvariantWordEquiv_evaluation_on_same_invariants e hs H q β y).symm
    _ = physicalWordEval e hs q ((V z).val ⊗ₜ[k] y.val) := by rw [hz]
    _ = physicalWordEval e hs p (z.val ⊗ₜ[k] (U.symm y).val) := hcov
    _ = _ := dualInvariantWordEquiv_evaluation_on_same_invariants e hs H p ℓ (U.symm y)

end LeanK6.ColoredSpheres.Braid.RibbonOperators
end
