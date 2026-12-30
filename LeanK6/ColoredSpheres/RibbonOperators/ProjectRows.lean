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

public import LeanK6.ColoredSpheres.RibbonOperators.GatherRows

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
# Projection of the cyclic braid to bar rotation
-/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace RibbonOperators
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral
universe u v w
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]

open LeanK6.PeriodMaps LeanK6.PeriodMaps.Family
variable {I : Type} [DecidableEq I] (C : I → Label k J) (T : Crossing k J)
local notation "U" => fun p => Label.X (wordOf C p)
local notation "α" => fun p => Label.act (wordOf C p)
local notation "B" => DiskAlg C T
local notation "χ" => diskAct C T
local notation "π₀" => single C T
local notation "Pₘ" => pieces C T
local notation "Aₘ" => multiAction C T
local notation "F₄" => bundles C T
local notation "F₅" => chamber C T
local notation "A₄" => multiAction C T 3
local notation "A₅" => multiAction C T 4

open LeanK6.PeriodMaps.Unpack

/-- The maps `pieces.q` in bar coordinates. -/
def readRows : ∀ m (i : (Pₘ m).index), (Pₘ m).leaf i →ₗ[k] Payload k B m
  | 0, i => π₀ i
  | m+1, i => TensorProduct.map (π₀ i.1) (readRows m i.2)

theorem readRows_equiv (m : ℕ) (i : (Pₘ m).index) :
    Equivariant ((Aₘ m).src i) (tensorAct χ m) (readRows C T m i) := by
  induction m with
  | zero => exact single_equiv C T i
  | succ m ih => exact pair_map _ _ _ _ _ _ (single_equiv C T i.1) (ih i.2)

theorem readRows_assoc {X Y Z U' V W : Type*} [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
    [AddCommGroup U'] [Module k U'] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (a : X →ₗ[k] U') (b : Y →ₗ[k] V) (c : Z →ₗ[k] W)
    (x : X) (w : Y ⊗[k] Z) :
    (TensorProduct.assoc k U' V W).symm (a x ⊗ₜ[k] TensorProduct.map b c w) =
      TensorProduct.map (TensorProduct.map a b) c ((TensorProduct.assoc k X Y Z).symm (x ⊗ₜ[k] w)) := by
  induction w using TensorProduct.inductionOn with
  | add y z hy hz => simp only [map_add,TensorProduct.tmul_add,hy,hz]
  | tmul y z => simp only [TensorProduct.map_tmul,TensorProduct.assoc_symm_tmul]

theorem readRows_gather (m : ℕ) (i : (Pₘ (m+1)).index) (x : (Pₘ (m+1)).leaf i) :
    gather k B m (readRows C T (m+1) i x) =
      TensorProduct.map (readRows C T m (allBut C T m i)) (π₀ (finalRow C T m i))
        (gatherRows C T m i x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    obtain ⟨p,i⟩ := i
    change U p ⊗[k] (Pₘ (m+1)).leaf i at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y =>
      change (TensorProduct.assoc k B (Payload k B m) B).symm
        (π₀ p x ⊗ₜ[k] gather k B m (readRows C T (m+1) i y)) = _
      rw [ih]
      exact readRows_assoc (π₀ p) (readRows C T m (allBut C T m i)) (π₀ (finalRow C T m i))
        x (gatherRows C T m i y)

theorem readRows_cycle (m : ℕ) (i : (Pₘ (m+1)).index) (x : (Pₘ (m+1)).leaf i) :
    spin χ T m (readRows C T (m+1) i x) =
      readRows C T (m+1) (shiftRows C T m i) (cycleRows C T m i x) := by
  rw [spin,LinearEquiv.trans_apply,readRows_gather]
  exact T.natural _ _ _ _ _ _ (readRows_equiv C T m (allBut C T m i))
    (single_equiv C T (finalRow C T m i)) _

theorem turn_spin (i : (F₄).index) (x : invSpace ((A₄).src i)) :
    spin χ T 2 ((F₄).q i x.val) = (F₄).q (cycle C T i) (turn C T i x).val :=
  readRows_cycle C T 2 i x.val

theorem turn5_spin (i : (F₅).index) (x : invSpace ((A₅).src i)) :
    spin χ T 3 ((F₅).q i x.val) =
      (F₅).q (shiftRows C T 3 i) (turn5 C T i x).val :=
  readRows_cycle C T 3 i x.val

end RibbonOperators
end LeanK6.ColoredSpheres.Braid


