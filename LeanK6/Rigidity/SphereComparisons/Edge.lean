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

public import LeanK6.Rigidity.SphereComparisons.Front
public import LeanK6.Rigidity.SphereComparisons.Cap

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 680000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

/-! # The two sectors of an adjacent colored crossing, before and after Haar projection -/

noncomputable section

open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral LeanK6.TraceBounds.AntipodeTrace

namespace LeanK6.ColoredSpheres.Braid.RibbonOperators
open DiskBraids

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]
  {n : ℕ} {d : Fin n → ℕ}
  (e : J ≃ₐ[k] SplitAlg k d) (T : Crossing k J)
  (hs : Function.Involutive (antipode k (A := J)))

/-- Each of the three edges has the same adjacent labels, prefix, suffix and exchange. -/
theorem doubledTaggedEdge_regroup
    (P Q : List (Fin n)) (i j : Fin n)
    (w : (doubleWord e (P ++ i :: j :: Q)).X) :
    wordSectorRegroup e (P ++ j :: i :: Q)
        (literalTaggedEdge (diagonal e) (T.doubled hs) P Q i j w) =
      TensorProduct.map (literalTaggedEdge (letter e) T P Q i j).toLinearMap
        (literalTaggedEdge (dualLetter e) (T.reverse hs) P Q i j).toLinearMap
        (wordSectorRegroup e (P ++ i :: j :: Q) w) := by
  let p := P ++ i :: j :: Q
  let h := exchange_pos P i j Q
  change wordSectorRegroup e (P ++ j :: i :: Q)
    (changeOf (diagonal e) h (edge (diagonal e) (T.doubled hs) P.length p w)) = _
  rw [regroup_change, doubledEdge_regroup, TensorProduct.map_map]
  rfl

theorem integral_tensor_natural
    {A B D F : Type*}
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup D] [Module k D] [AddCommGroup F] [Module k F]
    (E : Integral k J)
    (a : J →ₐ[k] Module.End k A) (b : J →ₐ[k] Module.End k B)
    (d : J →ₐ[k] Module.End k D) (f : J →ₐ[k] Module.End k F)
    (u : A ≃ₗ[k] D) (v : B ≃ₗ[k] F)
    (hu : LeanK6.PeriodMaps.InvariantIntegral.Equivariant a d u.toLinearMap) (hv : LeanK6.PeriodMaps.InvariantIntegral.Equivariant b f v.toLinearMap)
    (x : A ⊗[k] B) :
    TensorProduct.map (P E d) (P E f) (TensorProduct.map u.toLinearMap v.toLinearMap x) =
      TensorProduct.map (onInvEquiv a d u hu).toLinearMap (onInvEquiv b f v hv).toLinearMap
        (TensorProduct.map (P E a) (P E b) x) := by
  have h₁ : (P E d).comp u.toLinearMap = (onInvEquiv a d u hu).toLinearMap.comp (P E a) :=
    (LeanK6.PeriodMaps.InvariantIntegral.natural E a d u.toLinearMap hu).symm
  have h₂ : (P E f).comp v.toLinearMap = (onInvEquiv b f v hv).toLinearMap.comp (P E b) :=
    (LeanK6.PeriodMaps.InvariantIntegral.natural E b f v.toLinearMap hv).symm
  rw [TensorProduct.map_map, TensorProduct.map_map, h₁, h₂]

/-- The forward Haar reading uses exactly the same paired action on the invariant vectors. -/
theorem wordProductInvariants_tagged
    (E : Integral k J) (P Q : List (Fin n)) (i j : Fin n)
    (w : invSpace (doubleWord e (P ++ i :: j :: Q)).act) :
    wordProductInvariants E e (P ++ j :: i :: Q)
        (literalTaggedEdge_onInv (diagonal e) (T.doubled hs) P Q i j w) =
      TensorProduct.map (literalTaggedEdge_onInv (letter e) T P Q i j).toLinearMap
        (literalTaggedEdge_onInv (dualLetter e) (T.reverse hs) P Q i j).toLinearMap
        (wordProductInvariants E e (P ++ i :: j :: Q) w) := by
  rw [wordProductInvariants_read, wordProductInvariants_read]
  have hval : (literalTaggedEdge_onInv (diagonal e) (T.doubled hs) P Q i j w).val =
      literalTaggedEdge (diagonal e) (T.doubled hs) P Q i j w.val := rfl
  rw [hval, doubledTaggedEdge_regroup]
  exact integral_tensor_natural E _ _ _ _
    (literalTaggedEdge (letter e) T P Q i j)
    (literalTaggedEdge (dualLetter e) (T.reverse hs) P Q i j)
    (literalTaggedEdge_equiv (letter e) T P Q i j)
    (literalTaggedEdge_equiv (dualLetter e) (T.reverse hs) P Q i j) _

/-- The inverse reading sends a pure pair to the original doubled word with its Haar projection. -/
theorem wordProductInvariants_symm_tagged
    (E : Integral k J) (P Q : List (Fin n)) (i j : Fin n)
    (x : invSpace (word e (P ++ i :: j :: Q)).act)
    (y : invSpace (dualWord e (P ++ i :: j :: Q)).act) :
    literalTaggedEdge_onInv (diagonal e) (T.doubled hs) P Q i j
        ((wordProductInvariants E e (P ++ i :: j :: Q)).symm (x ⊗ₜ[k] y)) =
      (wordProductInvariants E e (P ++ j :: i :: Q)).symm
        ((literalTaggedEdge_onInv (letter e) T P Q i j x) ⊗ₜ[k]
         (literalTaggedEdge_onInv (dualLetter e) (T.reverse hs) P Q i j y)) := by
  apply (wordProductInvariants E e (P ++ j :: i :: Q)).injective
  rw [wordProductInvariants_tagged, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, TensorProduct.map_tmul]
  rfl

end LeanK6.ColoredSpheres.Braid.RibbonOperators
