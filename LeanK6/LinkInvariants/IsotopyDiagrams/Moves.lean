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

public import LeanK6.LinkInvariants.Braiding.Rows

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Movies
open CategoryTheory LeanK6.Statements.Links
open Braiding (Row strand flatten)
open scoped Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 7500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7000
variable {C : Type} {a b c d u v w x y z : Row C}

abbrev End (C : Type) := C × Bool

abbrev flip (i : End C) : End C := (i.1,!i.2)

abbrev pin (i : End C) : Row C := strand i.1 i.2

inductive Step (C : Type) : Row C → Row C → Type
  | cup (i : End C) : Step C 1 (pin i * pin (flip i))
  | cap (i : End C) : Step C (pin (flip i) * pin i) 1
  | cross (s : Bool) (i j : End C) : Step C (pin i * pin j) (pin j * pin i)

inductive Raw (C : Type) : Row C → Row C → Type
  | idle (x : Row C) : Raw C x x
  | play {a b : Row C} (l : Row C) (i : Step C a b) (r : Row C) :
      Raw C (l * a * r) (l * b * r)
  | seq {a b c : Row C} : Raw C a b → Raw C b c → Raw C a c

scoped infixr:80 " ≫ₚ " => Raw.seq

def pad (l : Row C) (r : Row C) : {a b : Row C} → Raw C a b → Raw C (l*a*r) (l*b*r)
  | _,_,.idle x => .idle _
  | _,_,.play m p n => .play (l*m) p (n*r)
  | _,_,.seq f g => pad l r f ≫ₚ pad l r g

theorem pad_pad (l r m n : Row C) (f : Raw C a b) :
    pad l r (pad m n f) = pad (l*m) (n*r) f := by
  induction f with
  | idle | play => rfl
  | seq _ _ i j => rw [pad,pad,pad,i,j]

theorem pad_one (f : Raw C a b) : pad 1 1 f = f := by
  induction f with
  | idle | play => rfl
  | seq _ _ i j => rw [pad,i,j]

open Raw

inductive Edit : ∀ {a b : Row C}, Raw C a b → Raw C a b → Prop
  | distant {a b c d : Row C} (i : Step C a b) (j : Step C c d) (m : Row C) :
      Edit (play 1 i (m*c) ≫ₚ play (b*m) j 1)
        (play (a*m) j 1 ≫ₚ play 1 i (m*d))
  | cancel (s : Bool) (i j : End C) :
      Edit (play 1 (.cross s i j) 1 ≫ₚ play 1 (.cross (!s) j i) 1)
        (idle (pin i * pin j))
  | triple (i j k : End C) :
      Edit (play 1 (.cross true i j) (pin k) ≫ₚ play (pin j) (.cross true i k) 1 ≫ₚ
        play 1 (.cross true j k) (pin i))
        (play (pin i) (.cross true j k) 1 ≫ₚ play 1 (.cross true i k) (pin j) ≫ₚ
        play (pin k) (.cross true i j) 1)
  | below (s : Bool) (i j : End C) :
      Edit (play 1 (.cup i) (pin j) ≫ₚ play (pin i) (.cross s (flip i) j) 1)
        (play (pin j) (.cup i) 1 ≫ₚ play 1 (.cross (!s) j i) (pin (flip i)))
  | above (s : Bool) (i j : End C) :
      Edit (play 1 (.cross s (flip i) j) (pin i) ≫ₚ play (pin j) (.cap i) 1)
        (play (pin (flip i)) (.cross (!s) j i) 1 ≫ₚ play 1 (.cap i) (pin j))
  | straighten (i : End C) :
      Edit (play 1 (.cup i) (pin i) ≫ₚ play (pin i) (.cap i) 1) (idle (pin i))
  | straighten' (i : End C) :
      Edit (play (pin (flip i)) (.cup i) 1 ≫ₚ play 1 (.cap i) (pin (flip i))) (idle (pin (flip i)))
  | hook (s : Bool) (i : C) :
      Edit (play 1 (.cup (i,true)) 1 ≫ₚ play 1 (.cross s (i,true) (i,false)) 1)
        (play 1 (.cup (i,false)) 1)

inductive Agrees : ∀ {a b : Row C}, Raw C a b → Raw C a b → Prop
  | refl {a b : Row C} (f : Raw C a b) : Agrees f f
  | symm {a b : Row C} {f g : Raw C a b} : Agrees f g → Agrees g f
  | trans {a b : Row C} {f g h : Raw C a b} : Agrees f g → Agrees g h → Agrees f h
  | seq {a b c : Row C} {f g : Raw C a b} {h k : Raw C b c} :
      Agrees f g → Agrees h k → Agrees (f ≫ₚ h) (g ≫ₚ k)
  | pad (l r : Row C) {a b : Row C} {f g : Raw C a b} :
      Agrees f g → Agrees (pad l r f) (pad l r g)
  | start {a b : Row C} (f : Raw C a b) : Agrees (idle a ≫ₚ f) f
  | stop {a b : Row C} (f : Raw C a b) : Agrees (f ≫ₚ idle b) f
  | assoc {a b c d : Row C} (f : Raw C a b) (g : Raw C b c) (h : Raw C c d) :
      Agrees ((f ≫ₚ g) ≫ₚ h) (f ≫ₚ g ≫ₚ h)
  | move {a b : Row C} {f g : Raw C a b} : Edit f g → Agrees f g

end LeanK6.Divisibility.Movies
end

