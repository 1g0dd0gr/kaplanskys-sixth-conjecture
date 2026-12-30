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

public import LeanK6.Rigidity.SphereComparisons.Edge
public import LeanK6.Rigidity.SphereComparisons.Factor

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 680000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

/-! # Orientation duality for an adjacent crossing

Regroup the doubled word and apply Haar projection in the two sectors.
The second factor becomes a functional by undoing the positive half-twist
in the reverse category and evaluating with the rigid pairing. -/

noncomputable section

open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral LeanK6.TraceBounds.AntipodeTrace

namespace LeanK6.ColoredSpheres.Braid.RibbonOperators

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]
  {n : ℕ} {d : Fin n → ℕ}
  (e : J ≃ₐ[k] SplitAlg k d) (T : Crossing k J)
  (hs : Function.Involutive (antipode k (A := J))) (H : Integral k J)

local notation "V" => fun p => invSpace (Label.act (word e p))
local notation "W" => fun p => invSpace (Label.act (doubleWord e p))
local notation "D" => fun p => invSpace (Label.act (dualWord e p))

theorem back_onInv_length {m : ℕ} (p : List (Fin n)) (hp : p.length = m) :
    originalInversePositivePhysical_onInv e hs T p hp =
      originalInversePositivePhysical_onInv e hs T p rfl := by
  subst m
  rfl

/-- The map from the dual-label sector in the original order to the dual of the block. -/
def reversedInvariantsToDual (p : List (Fin n)) : D p ≃ₗ[k] Dual k (V p) :=
  (originalInversePositivePhysical_onInv e hs T p rfl).trans
    (dualInvariantWordEquiv e hs H p).symm

theorem reversedInvariantsToDual_tagged (P Q : List (Fin n)) (i j : Fin n) (z : D (P ++ i :: j :: Q)) :
    reversedInvariantsToDual e T hs H (P ++ j :: i :: Q)
        (literalTaggedEdge_onInv (dualLetter e) (T.reverse hs) P Q i j z) =
      (reversedInvariantsToDual e T hs H (P ++ i :: j :: Q) z).comp
        (literalTaggedEdge_onInv (letter e) T P Q i j).symm.toLinearMap := by
  have hq : (P ++ j :: i :: Q).length = (P ++ i :: j :: Q).length := by simp
  have h := originalSp_rightFactor_tagged e hs T H P Q i j rfl hq z
  dsimp only at h
  rw [back_onInv_length e T hs _ hq] at h
  exact h

/-- The sphere block identification in disk coordinates. -/
def invariantsToEndomorphisms (p : List (Fin n)) : W p ≃ₗ[k] Module.End k (V p) :=
  (wordProductInvariants H e p).trans
    ((TensorProduct.congr (LinearEquiv.refl k (V p)) (reversedInvariantsToDual e T hs H p)).trans
      (firstDualRankOne (k := k) («V» := V p)))

theorem invariantsToEndomorphisms_symm_tmul (p : List (Fin n)) (x : V p) (y : D p) (z : V p) :
    invariantsToEndomorphisms e T hs H p ((wordProductInvariants H e p).symm (x ⊗ₜ[k] y)) z =
      reversedInvariantsToDual e T hs H p y z • x := by
  rw [invariantsToEndomorphisms, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.trans_apply, TensorProduct.congr_tmul, firstDualRankOne_read]
  rfl

/-- Evaluation after applying the original doubled Haar projector. -/
theorem invariantsToEndomorphisms_invariantIntegral_tmul (p : List (Fin n)) (x : V p) (y : D p) (z : V p) :
    invariantsToEndomorphisms e T hs H p (P (doubleIntegral H) (doubleWord e p).act
        ((wordSectorRegroup e p).symm (x.val ⊗ₜ[k] y.val))) z =
      reversedInvariantsToDual e T hs H p y z • x := by
  rw [← wordProductInvariants_symm_tmul, invariantsToEndomorphisms_symm_tmul]

/-- The action of the adjacent generator on the doubled block is conjugation by the
corresponding generator on the ordinary block. -/
theorem invariantsToEndomorphisms_tagged (P Q : List (Fin n)) (i j : Fin n)
    (w : W (P ++ i :: j :: Q)) (z : V (P ++ i :: j :: Q)) :
    invariantsToEndomorphisms e T hs H (P ++ j :: i :: Q)
        (literalTaggedEdge_onInv (diagonal e) (T.doubled hs) P Q i j w)
        (literalTaggedEdge_onInv (letter e) T P Q i j z) =
      literalTaggedEdge_onInv (letter e) T P Q i j
        (invariantsToEndomorphisms e T hs H (P ++ i :: j :: Q) w z) := by
  obtain ⟨v, rfl⟩ := (wordProductInvariants H e (P ++ i :: j :: Q)).symm.surjective w
  induction v using TensorProduct.inductionOn with
  | add v v' hv hv' => simp only [map_add, LinearMap.add_apply, hv, hv']
  | tmul x y =>
    rw [wordProductInvariants_symm_tagged,
      invariantsToEndomorphisms_symm_tmul, invariantsToEndomorphisms_symm_tmul, reversedInvariantsToDual_tagged,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, map_smul]

end LeanK6.ColoredSpheres.Braid.RibbonOperators
