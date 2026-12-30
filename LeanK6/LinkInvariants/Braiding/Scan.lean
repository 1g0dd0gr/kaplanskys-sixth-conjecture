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

@[elab_without_expected_type]
def takePos (s : Bool) (t : C) (f : a ⟶ pos t * b) : a ⟶ b * pos t :=
  f ≫ cross s (pos t) b

@[elab_without_expected_type]
def takeNeg (t : C) (f : a ⟶ neg t * b) : pos t * a ⟶ b :=
  (𝟙 (pos t) ⊚ f) ≫ (cap t false ⊚ 𝟙 b)

def scan : ∀ (l : List (C × Bool)) {a b : Row C}, (a ⟶ pack l * b) → Prop
  | [], a, b, f => Traced (x:=a) (y:=b) f
  | (t,true)::l, a, b, f => scan l (a:=a) (b:=b*pos t) (takePos true t (b:=pack l*b) f)
  | (t,false)::l, a, b, f => scan l (a:=pos t*a) (b:=b) (takeNeg t (b:=pack l*b) f)

def State (w : Row C) {a b : Row C} (f : a ⟶ w*b) : Prop :=
  scan (cells w) (a:=a) (b:=b) ((pack_cells w).symm ▸ f)

theorem cells_pack (l : List (C × Bool)) : cells (pack l) = l := by
  rw [cells,pack_act,List.append_nil]

theorem state_pack (l : List (C × Bool)) (f : a ⟶ pack l * b) :
    State (pack l) f ↔ scan l f := by
  have aux (r : List (C × Bool)) (hr : r = l) (h : pack l = pack r) :
      scan r (a:=a) (b:=b) (h ▸ f) ↔ scan l f := by
    subst r
    rfl
  exact aux (cells (pack l)) (cells_pack l) (pack_cells _).symm

theorem state_one (f : a ⟶ b) : State 1 (b:=b) f ↔ Traced f :=
  state_pack [] (a:=a) (b:=b) f

theorem state_pos (t : C) (w : Row C) (f : a ⟶ pos t * w * b) :
    State (pos t * w) f ↔ State w (b:=b*pos t) (takePos true t (b:=w*b) f) := by
  revert f
  rw [← pack_cells w]
  intro f
  exact (state_pack ((t,true)::cells w) (b:=b) f).trans (state_pack (cells w) (b:=b*pos t) _).symm

theorem state_neg (t : C) (w : Row C) (f : a ⟶ neg t * w * b) :
    State (neg t * w) f ↔ State w (b:=b) (takeNeg t (b:=w*b) f) := by
  revert f
  rw [← pack_cells w]
  intro f
  exact (state_pack ((t,false)::cells w) (b:=b) f).trans (state_pack (cells w) (b:=b) _).symm

end LeanK6.Divisibility.Braiding
end
