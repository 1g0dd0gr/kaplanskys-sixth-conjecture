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
public import LeanK6.Rigidity.PeriodMaps.PrimitiveValues

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 160000

/-! Marking transport and content on the invariant tensor of a raw
presentation. A full frame turn in one disk acts trivially after passing
to the disk quotient, even when it acts nontrivially before passage. -/
noncomputable section
namespace LeanK6.PeriodMaps.Family
open Module TensorProduct
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open Selection Unpack InvariantIntegral
open LeanK6.ColoredSpheres.Bar
open scoped LeanK6.ColoredSpheres.Bar

variable {k : Type} [Field k] {J : Type*} [Ring J] [HopfAlgebra k J]
  {ι : Type} [DecidableEq ι] (C : ι → Label k J) (T : Crossing k J)
local notation "U" => fun p => Label.X (wordOf C p)
local notation "B" => DiskAlg C T
local notation "χ" => diskAct C T
local notation "P" => pieces C T
local notation "A" => multiAction C T

def frameSlot : ∀ m (i : (P m).index), ℕ → Module.End k ((P m).leaf i)
  | 0, i, _ => (wordOf C i).act T.curl
  | m+1, ⟨p,i⟩, 0 => TensorProduct.map ((wordOf C p).act T.curl) LinearMap.id
  | m+1, ⟨_,i⟩, n+1 => TensorProduct.map LinearMap.id (frameSlot m i n)

theorem frameSlot_fixed (ht : χ T.curl = 1)
    (m : ℕ) (i : (P m).index) (n : ℕ) (y : (P m).leaf i) :
    (P m).q i (frameSlot C T m i n y) = (P m).q i y := by
  have one (p : List ι) (x : U p) : single C T p ((wordOf C p).act T.curl x) = single C T p x := by
    rw [← diskAct_single, ht, one_apply_eq_self]
  induction m generalizing n with
  | zero => exact one i y
  | succ m ih =>
    rcases i with ⟨p,i⟩
    change U p ⊗[k] (P m).leaf i at y
    induction y using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul x y =>
      change TensorProduct.map (single C T p) ((P m).q i)
        (frameSlot C T (m+1) (p,i) n (x ⊗ₜ[k] y)) =
        TensorProduct.map (single C T p) ((P m).q i) (x ⊗ₜ[k] y)
      cases n with
      | zero =>
        change TensorProduct.map (single C T p) ((P m).q i)
          (TensorProduct.map ((wordOf C p).act T.curl) LinearMap.id (x ⊗ₜ[k] y)) = _
        rw [TensorProduct.map_tmul, TensorProduct.map_tmul, one, TensorProduct.map_tmul]
        rfl
      | succ n =>
        change TensorProduct.map (single C T p) ((P m).q i)
          (TensorProduct.map LinearMap.id (frameSlot C T m i n) (x ⊗ₜ[k] y)) = _
        rw [TensorProduct.map_tmul, TensorProduct.map_tmul, ih, TensorProduct.map_tmul]
        rfl

variable [Fintype ι] [CharZero k] (α : ι → ℕ)

theorem row_onFour (i : (P 3).index) (hi : hits C T 3 α i) (x : invSpace ((A 3).src i)) :
    onFour C T α ((P 3).q i x.val) := by
  refine ⟨(onInv _ _ _ ((A 3).q i) x).property, ?_, ?_⟩
  · exact (cut_on C T 3 i x.val).trans (ite_eq_left hi.1)
  · have h := color_on C T 3 i x.val
    rw [hi.2] at h
    exact h

end LeanK6.PeriodMaps.Family
