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

public import LeanK6.ColoredSpheres.RibbonOperators.BlockTracks
public import LeanK6.ColoredSpheres.RibbonOperators.AdjacentRaw
public import LeanK6.Rigidity.PeriodMaps.DiskTracks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 7200
set_option synthInstance.maxHeartbeats 195000
set_option maxRecDepth 6800

/-! §4.2. An adjacent gluing preserves the entire word, including its
order. Moving the last disk to the front is the positive exchange of
the two uncut blocks. The tagged carrier keeps track of reassociation. -/
noncomputable section
namespace LeanK6.PeriodMaps.Family
open Module TensorProduct InvariantIntegral
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open DiskBraids

variable {k : Type} [Field k] {J : Type*} [Ring J] [HopfAlgebra k J]
  {I : Type} [DecidableEq I] (C : I → Label k J) (T : Crossing k J)
local notation "P" => pieces C T
local notation "A" => multiAction C T
local notation "U" => fun p => Label.X (wordOf C p)
local notation "W" => fun p => Label.act (wordOf C p)
local notation "R" => rows C T
local notation "J₀" => joinRows C T
local notation "B" => RibbonOperators.allBut C T
local notation "Z" => RibbonOperators.finalRow C T

theorem adj_cell (m : ℕ) (i : (P (m+1)).index) (l : ℕ) (x : (P (m+1)).leaf i) :
    cell C (R (m+1) i) (J₀ (m+1) i x) =
      cell C (R m (RibbonOperators.adjIndex C T m i l))
        (J₀ m (RibbonOperators.adjIndex C T m i l) (RibbonOperators.adjRaw C T m i l x)) := by
  induction m generalizing l with
  | zero =>
    rcases i with ⟨p,q⟩
    change U p ⊗[k] U q at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add]; exact cell_add C hx hy
    | tmul x y => rfl
  | succ m ih =>
    rcases i with ⟨p,i⟩
    change U p ⊗[k] (P (m+1)).leaf i at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add]; exact cell_add C hx hy
    | tmul x y =>
      cases l with
      | succ l => exact congrArg (attachCell C p x) (ih i l y)
      | zero =>
        rcases i with ⟨q,i⟩
        change U q ⊗[k] (P m).leaf i at y
        induction y using TensorProduct.inductionOn with
        | add y z hy hz => simp only [TensorProduct.tmul_add, map_add]; exact cell_add C hy hz
        | tmul y z => exact attachCell_join C p q (R m i) x y (J₀ m i z)

theorem gather_cell (m : ℕ) (i : (P (m+1)).index) (x : (P (m+1)).leaf i) :
    cell C (R (m+1) i) (J₀ (m+1) i x) =
      cell C (R m (B m i) ++ Z m i) (joinOf C (R m (B m i)) (Z m i)
        (TensorProduct.map (J₀ m (B m i)).toLinearMap LinearMap.id (RibbonOperators.gatherRows C T m i x))) := by
  induction m with
  | zero =>
    rcases i with ⟨p,q⟩
    change U p ⊗[k] U q at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add]; exact cell_add C hx hy
    | tmul x y => rfl
  | succ m ih =>
    rcases i with ⟨(p : List I),i⟩
    change U p ⊗[k] (P (m+1)).leaf i at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add]; exact cell_add C hx hy
    | tmul x y =>
      refine (congrArg (attachCell C p x) (ih i y)).trans ?_
      let a := TensorProduct.assoc k (U p) ((P m).leaf (B m i)) (U (Z m i))
      change cell C (p ++ (R m (B m i) ++ Z m i))
        (joinOf C p (R m (B m i) ++ Z m i) (x ⊗ₜ[k]
          joinOf C (R m (B m i)) (Z m i)
            (TensorProduct.map (J₀ m (B m i)).toLinearMap LinearMap.id (RibbonOperators.gatherRows C T m i y)))) =
        cell C ((p ++ R m (B m i)) ++ Z m i) (joinOf C (p ++ R m (B m i)) (Z m i)
          (TensorProduct.map (J₀ (m+1) (p,B m i)).toLinearMap LinearMap.id
            (a.symm (x ⊗ₜ[k] RibbonOperators.gatherRows C T m i y))))
      generalize RibbonOperators.gatherRows C T m i y = z
      induction z using TensorProduct.inductionOn with
      | add u v hu hv => simp only [map_add, TensorProduct.tmul_add]; exact cell_add C hu hv
      | tmul u v => exact attachCell_join C p (R m (B m i)) (Z m i) x (J₀ m (B m i) u) v

def RotationTrack (m : ℕ) (i : (P (m+1)).index) :=
  BlockTrack (Z m i).length (R m (B m i)).length

theorem rotation_cell (m : ℕ) (i : (P (m+1)).index) {n : ℕ} (hn : (R (m+1) i).length = n) :
    ∃ g : DiskBraids.Disk n, RotationTrack C T m i n g ∧
      ∀ x, braidOf C T n g (cell C (R (m+1) i) (J₀ (m+1) i x)) =
        cell C (R (m+1) (RibbonOperators.shiftRows C T m i))
          (J₀ (m+1) (RibbonOperators.shiftRows C T m i) (RibbonOperators.cycleRows C T m i x)) := by
  have len : (R m (B m i) ++ Z m i).length = n :=
    (congrArg List.length (cell_fst C (gather_cell C T m i 0))).symm.trans hn
  obtain ⟨g,hg,h⟩ := block_tracks C T (R m (B m i)) (Z m i) len
  refine ⟨g,hg,?_⟩
  intro x
  rw [gather_cell, h, cross_join]
  have hid : Equivariant (W (Z m i)) (W (Z m i))
      (LinearMap.id : U (Z m i) →ₗ[k] U (Z m i)) := fun _ _ => rfl
  rw [T.natural ((A m).src (B m i)) (W (R m (B m i))) (W (Z m i)) (W (Z m i))
    (J₀ m (B m i)).toLinearMap LinearMap.id (joinRows_equiv C T m (B m i)) hid] <;> rfl

end LeanK6.PeriodMaps.Family
end
