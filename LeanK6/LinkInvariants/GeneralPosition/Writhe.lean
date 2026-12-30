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
public import LeanK6.LinkInvariants.GeneralPosition.Curls

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.LinkPosition

variable {V : Type*}

open LeanK6.Statements.Links LeanK6.Divisibility.Framing

variable {C : Type} {a b : Ends C}

def flow (P : C → Bool) : Ends C → ℤ
  | .empty => 0
  | .strand c o => if P c then (if o then 1 else -1) else 0
  | .beside a b => flow P a + flow P b

def writhe (P : C → Bool) : ∀ {a b : Ends C}, Tangle C a b → ℤ
  | _, _, .stack f g => writhe P f + writhe P g
  | _, _, .beside f g => writhe P f + writhe P g
  | _, _, .over a b => flow P a * flow P b
  | _, _, .under a b => -(flow P a * flow P b)
  | _, _, .wires _ | _, _, .assoc .. | _, _, .assocInv ..
  | _, _, .left _ | _, _, .right _ | _, _, .leftInv _ | _, _, .rightInv _
  | _, _, .cup .. | _, _, .cap .. => 0

theorem flow_conserved (P : C → Bool) (f : Tangle C a b) : flow P a = flow P b := by
  induction f with
  | stack _ _ ih jh => exact ih.trans jh
  | beside _ _ ih jh => exact congrArg₂ (· + ·) ih jh
  | cup c o | cap c o => cases o <;> cases h : P c <;> simp [flow,h]
  | _ => simp [flow,add_comm,add_assoc]

theorem writhe_cupR (P : C → Bool) (a : Ends C) : writhe P (.cupR a) = 0 := by
  induction a <;> simp_all [Tangle.cupR,writhe]

theorem writhe_cupL (P : C → Bool) (a : Ends C) : writhe P (.cupL a) = 0 := by
  induction a with
  | empty => rfl
  | strand c o => cases o <;> rfl
  | beside a b ih jh => simp [Tangle.cupL,writhe,ih,jh]

theorem writhe_capR (P : C → Bool) (a : Ends C) : writhe P (.capR a) = 0 := by
  induction a <;> simp_all [Tangle.capR,writhe]

theorem writhe_capL (P : C → Bool) (a : Ends C) : writhe P (.capL a) = 0 := by
  induction a with
  | empty => rfl
  | strand c o => cases o <;> rfl
  | beside a b ih jh => simp [Tangle.capL,writhe,ih,jh]

theorem writhe_curlR (P : C → Bool) (c : C) (o : Bool) :
    writhe P (.curlR (.strand c o)) = if P c then 1 else 0 := by
  cases o <;> cases h : P c <;>
    simp [Tangle.curlR,writhe,writhe_capL,writhe_cupR,flow,h]

theorem writhe_inverse (P : C → Bool) (c : C) (o : Bool) :
    writhe P (inverseCurl (.strand c o)) = if P c then -1 else 0 := by
  cases o <;> cases h : P c <;>
    simp [inverseCurl,writhe,writhe_capL,writhe_cupR,flow,h]

theorem writhe_curlWord (P : C → Bool) (c : C) (o : Bool) (l : List Bool) :
    writhe P (curlWord (.strand c o) l) = if P c then winding l else 0 := by
  induction l with
  | nil => simp [curlWord,writhe,winding]
  | cons u l ih =>
    cases u <;> cases h : P c <;>
      simp [curlWord,writhe,writhe_curlR,writhe_inverse,ih,h,winding]

set_option maxHeartbeats 1500000 in
theorem writhe_isotopic (P : C → Bool) {f g : Tangle C a b} (h : Isotopic f g) :
    writhe P f = writhe P g := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | stack _ _ ih jh | beside _ _ ih jh => exact congrArg₂ (· + ·) ih jh
  | over_natural f g =>
    simp only [writhe,flow_conserved P f,flow_conserved P g]
    ring
  | full_turn f =>
    simp [Tangle.turnR,Tangle.turnL,writhe,writhe_capR,writhe_cupR,writhe_capL,writhe_cupL]
  | curls c o =>
    simp [Tangle.curlR,Tangle.curlL,writhe,writhe_capR,writhe_cupR,writhe_capL,writhe_cupL]
  | _ => simp [writhe,flow,add_assoc,add_comm,add_left_comm,mul_comm,mul_add,add_mul]

def framedWrithe (P : C → Bool) : FramedLink C → ℤ :=
  Quot.lift (writhe P) (fun _ _ h => writhe_isotopic P h)

end LeanK6.Divisibility.LinkPosition
end

