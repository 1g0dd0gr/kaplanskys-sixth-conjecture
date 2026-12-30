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

/-! # Four adjacent faces and the cyclic merger on the raw tensor words -/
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

def adjIndex : ∀ m, (Pₘ (m+1)).index → ℕ → (Pₘ m).index
  | 0, i, _ => (show List I from i.1) ++ (show List I from i.2)
  | _+1, i, 0 => ((show List I from i.1) ++ (show List I from i.2.1),i.2.2)
  | m+1, i, l+1 => (i.1,adjIndex m i.2 l)

/-- The adjacent merger on tensor words is a linear equivalence. -/
def adjRaw : ∀ m (i : (Pₘ (m+1)).index) (l : ℕ),
    (Pₘ (m+1)).leaf i ≃ₗ[k] (Pₘ m).leaf (adjIndex C T m i l)
  | 0, i, _ => joinOf C i.1 i.2
  | m+1, i, 0 =>
    (TensorProduct.assoc k (U i.1) (U i.2.1) ((Pₘ m).leaf i.2.2)).symm.trans
      ((joinOf C i.1 i.2.1).rTensor ((Pₘ m).leaf i.2.2))
  | m+1, i, l+1 => (adjRaw m i.2 l).lTensor (U i.1)

theorem adjRaw_equiv (m : ℕ) (i : (Pₘ (m+1)).index) (l : ℕ) :
    Equivariant ((Aₘ (m+1)).src i) ((Aₘ m).src (adjIndex C T m i l))
      (adjRaw C T m i l).toLinearMap := by
  induction m generalizing l with
  | zero => exact join_equiv C i.1 i.2
  | succ m ih =>
    cases l with
    | zero =>
      obtain ⟨p,q,i⟩ := i
      intro g x
      let c := (Aₘ m).src i
      let a := TensorProduct.assoc k (U p) (U q) ((Pₘ m).leaf i)
      have ha := equiv_symm _ _ a (reassoc (α p) (α q) c) g x
      have hl := lift_left _ _ c _ (join_equiv C p q) g (a.symm x)
      exact (congrArg ((joinOf C p q).rTensor ((Pₘ m).leaf i)) ha).trans hl
    | succ l => exact lift_right _ _ (α i.1) _ (ih i.2 l)

def merge (i : (F₅).index) (b : Fin 5) : (F₄).index :=
  if b.val = 4 then adjIndex C T 3 (shiftRows C T 3 i) 0 else adjIndex C T 3 i b.val

def glueRaw (i : (F₅).index) (b : Fin 5) :
    (F₅).leaf i ≃ₗ[k] (F₄).leaf (merge C T i b) :=
  match b with
  | 0 => adjRaw C T 3 i 0
  | 1 => adjRaw C T 3 i 1
  | 2 => adjRaw C T 3 i 2
  | 3 => adjRaw C T 3 i 3
  | 4 => (cycleRows C T 3 i).trans (adjRaw C T 3 (shiftRows C T 3 i) 0)

theorem glueRaw_equiv (i : (F₅).index) (b : Fin 5) :
    Equivariant ((A₅).src i) ((A₄).src (merge C T i b))
      (glueRaw C T i b).toLinearMap := by
  by_cases hb : b.val = 4
  · obtain rfl : b = 4 := Fin.ext hb
    intro g x
    exact (congrArg (adjRaw C T 3 (shiftRows C T 3 i) 0)
      (cycleRows_equiv C T 3 i g x)).trans
      (adjRaw_equiv C T 3 (shiftRows C T 3 i) 0 g (cycleRows C T 3 i x))
  · fin_cases b
    · exact adjRaw_equiv C T 3 i 0
    · exact adjRaw_equiv C T 3 i 1
    · exact adjRaw_equiv C T 3 i 2
    · exact adjRaw_equiv C T 3 i 3
    · exact (hb rfl).elim

def glue (i : (F₅).index) (b : Fin 5) :
    invSpace ((A₅).src i) →ₗ[k] invSpace ((A₄).src (merge C T i b)) :=
  onInv _ _ _ (glueRaw_equiv C T i b)

end RibbonOperators
end LeanK6.ColoredSpheres.Braid


