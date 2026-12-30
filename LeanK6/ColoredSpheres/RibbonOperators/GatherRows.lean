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

public import LeanK6.ColoredSpheres.RelativeHomology.BundleTests
public import LeanK6.ColoredSpheres.RelativeHomology.Spin
public import LeanK6.ColoredSpheres.RelativeHomology.Faces

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # Cyclic braids on raw leaves over arbitrary disk tuples -/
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

/-- Remove the final cluster of a nontrivial tuple. -/
def allBut : ∀ m, (Pₘ (m+1)).index → (Pₘ m).index
  | 0, i => i.1
  | m+1, i => (i.1,allBut m i.2)

def finalRow : ∀ m, (Pₘ (m+1)).index → List I
  | 0, i => i.2
  | m+1, i => finalRow m i.2

def shiftRows (m : ℕ) (i : (Pₘ (m+1)).index) : (Pₘ (m+1)).index :=
  (finalRow C T m i,allBut C T m i)

def gatherRows : ∀ m (i : (Pₘ (m+1)).index),
    (Pₘ (m+1)).leaf i ≃ₗ[k] (Pₘ m).leaf (allBut C T m i) ⊗[k] U (finalRow C T m i)
  | 0, i => LinearEquiv.refl k (U i.1 ⊗[k] U i.2)
  | m+1, i => ((gatherRows m i.2).lTensor (U i.1)).trans
      (TensorProduct.assoc k (U i.1) ((Pₘ m).leaf (allBut C T m i.2)) (U (finalRow C T m i.2))).symm

theorem gatherRows_equiv (m : ℕ) (i : (Pₘ (m+1)).index) :
    Equivariant ((Aₘ (m+1)).src i)
      (pair ((Aₘ m).src (allBut C T m i)) (α (finalRow C T m i)))
      (gatherRows C T m i).toLinearMap := by
  induction m with
  | zero => intro g x; rfl
  | succ m ih =>
    obtain ⟨p,i⟩ := i
    intro g x
    let b := (Aₘ m).src (allBut C T m i)
    let c := α (finalRow C T m i)
    let a := TensorProduct.assoc k (U p) ((Pₘ m).leaf (allBut C T m i)) (U (finalRow C T m i))
    let f := (gatherRows C T m i).toLinearMap.lTensor (U p)
    have hl := lift_right _ _ (α p) _ (ih i) g x
    have ha := equiv_symm _ _ a (reassoc (α p) b c) g (f x)
    exact (congrArg a.symm hl).trans ha

def cycleRows (m : ℕ) (i : (Pₘ (m+1)).index) :
    (Pₘ (m+1)).leaf i ≃ₗ[k] (Pₘ (m+1)).leaf (shiftRows C T m i) :=
  (gatherRows C T m i).trans
    (T.block ((Aₘ m).src (allBut C T m i)) (α (finalRow C T m i)))

theorem cycleRows_equiv (m : ℕ) (i : (Pₘ (m+1)).index) :
    Equivariant ((Aₘ (m+1)).src i) ((Aₘ (m+1)).src (shiftRows C T m i))
      (cycleRows C T m i).toLinearMap := by
  intro g x
  let b := (Aₘ m).src (allBut C T m i)
  let c := α (finalRow C T m i)
  exact (congrArg (T.block b c) (gatherRows_equiv C T m i g x)).trans
    (T.block_equivariant b c g (gatherRows C T m i x))

abbrev cycle (i : (F₄).index) : (F₄).index := shiftRows C T 2 i

def turn (i : (F₄).index) :
    invSpace ((A₄).src i) →ₗ[k] invSpace ((A₄).src (cycle C T i)) :=
  onInv _ _ _ (cycleRows_equiv C T 2 i)

def turn5 (i : (F₅).index) :
    invSpace ((A₅).src i) →ₗ[k] invSpace ((A₅).src (shiftRows C T 3 i)) :=
  onInv _ _ _ (cycleRows_equiv C T 3 i)

end RibbonOperators
end LeanK6.ColoredSpheres.Braid


