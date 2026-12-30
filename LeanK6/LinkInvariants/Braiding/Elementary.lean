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

public import LeanK6.LinkInvariants.Braiding.Braids

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 5200

namespace LeanK6.Divisibility.Braiding
open CategoryTheory LeanK6.Statements.Links
variable {C : Type}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {a b c d u v w x y z : Row C}

@[elab_as_elim]
theorem up_rows {P : Row C → Prop} (x : Row C) (hx : Up x) (nil : P 1)
    (more : ∀ t y, Up y → P y → P (pos t * y)) : P x := by
  induction x using rows with
  | empty => exact nil
  | cons t o y ih =>
    obtain ⟨h,hy⟩ := up_mul.mp hx
    have e : o = true := h (t,o) (List.mem_singleton.mpr rfl)
    subst o
    exact more t y hy (ih hy)

inductive Elementary : ∀ {x y : Row C}, (x ⟶ y) → Prop
  | id {x : Row C} (h : Up x) : Elementary (𝟙 x)
  | swap (s : Bool) (i j : C) {r : Row C} (hr : Up r) :
      Elementary (cross s (pos i) (pos j) ⊚ 𝟙 r)
  | next (i : C) {x y : Row C} {f : x ⟶ y} : Elementary f → Elementary (𝟙 (pos i) ⊚ f)
  | stack {x y z : Row C} {f : x ⟶ y} {g : y ⟶ z} :
      Elementary f → Elementary g → Elementary (f ≫ g)

namespace Elementary

theorem back {f : a ⟶ b} (h : Elementary f) (hx : Up x) : Elementary (f ⊚ 𝟙 x) := by
  induction h with
  | id hy => rw [both_id]; exact id (hy.join hx)
  | swap s i j hr => rw [← pad_pair]; exact swap s i j (hr.join hx)
  | next i _ ih => rw [pad_mix]; exact next i ih
  | stack _ _ ih ik => rw [← pad_right]; exact ih.stack ik

theorem front {f : a ⟶ b} (h : Elementary f) (hx : Up x) : Elementary (𝟙 x ⊚ f) := by
  refine up_rows (P:=fun x => Elementary (𝟙 x ⊚ f)) x hx ?_ (fun i y _ ih => ?_)
  · erw [nil_both]; exact h
  · rw [pair_pad]; exact next i ih

theorem single (s : Bool) (i : C) (hy : Up y) : Elementary (cross s (pos i) y) := by
  refine up_rows (P:=fun y => Elementary (cross s (pos i) y)) y hy ?_ (fun j z hz ih => ?_)
  · erw [cross_nil]; exact id (up_pos i)
  · rw [cross_right]; exact (swap s i j hz).stack (ih.next j)

theorem bundle (s : Bool) (hx : Up x) (hy : Up y) : Elementary (cross s x y) := by
  refine up_rows (P:=fun x => Elementary (cross s x y)) x hx ?_ (fun i z hz ih => ?_)
  · erw [nil_cross]; exact id hy
  · rw [cross_left]; exact (ih.next i).stack ((single s i hy).back hz)

end Elementary

theorem Braid.elementary {f : a ⟶ b} (h : Braid f) : Elementary f := by
  induction h with
  | wire h => exact .id h
  | cross s h k => exact .bundle s h k
  | thenDo _ _ ih ik => exact .stack ih ik
  | pair h k ih ik =>
    rw [← parallel_lr]
    exact (ih.back k.up.1).stack (ik.front h.up.2)

end LeanK6.Divisibility.Braiding
end
