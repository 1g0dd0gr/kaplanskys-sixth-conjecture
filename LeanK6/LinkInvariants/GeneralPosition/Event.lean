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
public import LeanK6.LinkInvariants.GeneralPosition.Slice

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.LinkPosition

variable {V : Type*}

inductive Move (V : Type*) where
  | birth (v i j : V)
  | death (v i j : V)
  | pass (v i j : V)
  | cross (i j : V) (over : Bool)

def Move.src : Move V → List V
  | .birth .. => []
  | .death _ i j => [i,j]
  | .pass _ i _ => [i]
  | .cross i j _ => [i,j]

def Move.tgt : Move V → List V
  | .birth _ i j => [i,j]
  | .death .. => []
  | .pass _ _ j => [j]
  | .cross i j _ => [j,i]

structure Event (V : Type*) where
  height : ℝ
  left : List V
  right : List V
  move : Move V

def Event.src (e : Event V) : List V := e.left ++ e.move.src ++ e.right

def Event.tgt (e : Event V) : List V := e.left ++ e.move.tgt ++ e.right

inductive AtMove (σ : Equiv.Perm V) (x y z : V → ℝ) (t : ℝ) : Move V → Prop where
  | birth (v i j : V) (yt : y v = t) (inc : Incident σ v i j)
      (hi : Above σ y i t) (hj : Above σ y j t)
      (ord : edgeSlope σ x y i < edgeSlope σ x y j) :
      AtMove σ x y z t (.birth v i j)
  | death (v i j : V) (yt : y v = t) (inc : Incident σ v i j)
      (hi : Below σ y i t) (hj : Below σ y j t)
      (ord : edgeSlope σ x y j < edgeSlope σ x y i) :
      AtMove σ x y z t (.death v i j)
  | pass (v i j : V) (yt : y v = t) (inc : Incident σ v i j)
      (hi : Below σ y i t) (hj : Above σ y j t) :
      AtMove σ x y z t (.pass v i j)
  | cross (i j : V) (over : Bool) (hit : Hit σ x y i j t)
      (ord : edgeSlope σ x y j < edgeSlope σ x y i)
      (over_iff : over = true ↔ edgeAt σ z y j t < edgeAt σ z y i t) :
      AtMove σ x y z t (.cross i j over)

structure Valid (σ : Equiv.Perm V) (x y z : V → ℝ) (e : Event V) : Prop where
  action : AtMove σ x y z e.height e.move
  before : ∀ h, h < e.height → Clear σ x y e.height h → Slice σ x y h e.src
  after : ∀ h, e.height < h → Clear σ x y e.height h → Slice σ x y h e.tgt

variable {σ : Equiv.Perm V} {x y z : V → ℝ} {i j v : V} {t : ℝ} {m : Move V} {e : Event V}

theorem AtMove.critical (a : AtMove σ x y z t m) : Critical σ x y t := by
  cases a with
  | birth v _ _ yt | death v _ _ yt | pass v _ _ yt => exact .inl ⟨v,yt⟩
  | cross i j _ hit => exact .inr ⟨i,j,hit⟩

theorem Valid.critical (a : Valid σ x y z e) : Critical σ x y e.height := a.action.critical

theorem Incident.endAt (hv : Incident σ v i j) (y : V → ℝ) : EndAt σ y i (y v) :=
  hv.first.elim (fun e => .inr (congrArg y e)) (fun e => .inl (congrArg y e))

theorem Incident.atMove (hv : Incident σ v i j) (r : Regular x y) (s : NoShort σ)
    (z : V → ℝ) : ∃ m, AtMove σ x y z (y v) m := by
  have ne := hv.slopes r s
  rcases (hv.endAt y).side r s with hi|hi <;> rcases (hv.symm.endAt y).side r s with hj|hj
  · rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨_,.death v j i rfl hv.symm hj hi h⟩
    · exact ⟨_,.death v i j rfl hv hi hj h⟩
  · exact ⟨_,.pass v i j rfl hv hi hj⟩
  · exact ⟨_,.pass v j i rfl hv.symm hj hi⟩
  · rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨_,.birth v i j rfl hv hi hj h⟩
    · exact ⟨_,.birth v j i rfl hv.symm hj hi h⟩

theorem Hit.atMove (H : Hit σ x y i j t) (r : Regular x y) (s : NoShort σ)
    (z : V → ℝ) : ∃ m, AtMove σ x y z t m := by
  rcases lt_or_gt_of_ne (H.slopes r s) with h|h
  · exact ⟨_,.cross j i (decide (edgeAt σ z y i t < edgeAt σ z y j t))
      H.symm h (by simp)⟩
  · exact ⟨_,.cross i j (decide (edgeAt σ z y j t < edgeAt σ z y i t))
      H h (by simp)⟩

theorem Critical.atMove (c : Critical σ x y t) (r : Regular x y) (s : NoShort σ)
    (z : V → ℝ) : ∃ m, AtMove σ x y z t m := by
  rcases c with ⟨v,rfl⟩ | ⟨i,j,H⟩
  · have hv : Incident σ v (σ.symm v) v := .inl ⟨rfl,rfl⟩
    exact hv.atMove r s z
  · exact H.atMove r s z

end LeanK6.Divisibility.LinkPosition
end

