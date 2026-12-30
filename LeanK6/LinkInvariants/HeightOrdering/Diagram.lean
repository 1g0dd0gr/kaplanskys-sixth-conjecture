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
public import LeanK6.LinkInvariants.HeightOrdering.Squares

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.Layering

open LeanK6.Divisibility.Braiding LeanK6.Statements.Links CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5000
set_option synthInstance.maxSize 5500

variable {C : Type}

inductive Diagram : Port C → Port C → Type
  | wires (A : Port C) : Diagram A A
  | single (i : ℤ) {x y : Row C} (f : x ⟶ y) : Diagram (.atom i x) (.atom i y)
  | swap (i j : ℤ) (x y : Row C) (s : Bool) (valid : HigherOver i j s) :
      Diagram (.join (.atom i x) (.atom j y)) (.join (.atom j y) (.atom i x))
  | split (i : ℤ) (x y : Row C) :
      Diagram (.atom i (x*y)) (.join (.atom i x) (.atom i y))
  | merge (i : ℤ) (x y : Row C) :
      Diagram (.join (.atom i x) (.atom i y)) (.atom i (x*y))
  | start (i : ℤ) : Diagram .empty (.atom i 1)
  | stop (i : ℤ) : Diagram (.atom i 1) .empty
  | assoc (A B D : Port C) : Diagram (.join (.join A B) D) (.join A (.join B D))
  | assocInv (A B D : Port C) : Diagram (.join A (.join B D)) (.join (.join A B) D)
  | left (A : Port C) : Diagram (.join .empty A) A
  | leftInv (A : Port C) : Diagram A (.join .empty A)
  | right (A : Port C) : Diagram (.join A .empty) A
  | rightInv (A : Port C) : Diagram A (.join A .empty)
  | pair {A B D E : Port C} (f : Diagram A B) (g : Diagram D E) :
      Diagram (.join A D) (.join B E)
  | stack {A B D : Port C} (f : Diagram A B) (g : Diagram B D) : Diagram A D

theorem Fits.unchanged {a b c : Row C} {p q : a ≅ b*c} (h : p.hom = q.hom) :
    Fits p q (𝟙 _) (𝟙 _) (𝟙 _) := by
  rw [Fits, both_id, Category.id_comp, Category.comp_id, h]

namespace Diagram

variable {A B D E : Port C}

def eval : {A B : Port C} → Diagram A B → (P : Mask) → (A.view P ⟶ B.view P)
  | _, _, .wires A, P => 𝟙 (A.view P)
  | _, _, .single i f, P => choose f (P i)
  | _, _, .swap i j x y s _, P => cross s (keep x (P i)) (keep y (P j))
  | _, _, .split i x y, P => expand x y (P i)
  | _, _, .merge i x y, P => collapse x y (P i)
  | _, _, .start i, P => create (P i)
  | _, _, .stop i, P => erase (P i)
  | _, _, .assoc A B D, P => 𝟙 (A.view P * B.view P * D.view P)
  | _, _, .assocInv A B D, P => 𝟙 (A.view P * B.view P * D.view P)
  | _, _, .left A, P => 𝟙 (A.view P)
  | _, _, .leftInv A, P => 𝟙 (A.view P)
  | _, _, .right A, P => 𝟙 (A.view P)
  | _, _, .rightInv A, P => 𝟙 (A.view P)
  | _, _, .pair f g, P => eval f P ⊚ eval g P
  | _, _, .stack f g, P => eval f P ≫ eval g P

abbrev full (f : Diagram A B) : A.full ⟶ B.full := f.eval allDepths

abbrev atDepth (f : Diagram A B) (z : ℤ) := f.eval (only z)

theorem eval_stack (f : Diagram A B) (g : Diagram B D) (P : Mask) :
    (f.stack g).eval P = f.eval P ≫ g.eval P := rfl

theorem eval_pair (f : Diagram A B) (g : Diagram D E) (P : Mask) :
    (f.pair g).eval P = f.eval P ⊚ g.eval P := rfl

theorem fits (f : Diagram A B) (P : Mask) (k : ℤ) :
    Fits (A.shuffle P k) (B.shuffle P k) (f.eval P) (f.eval (hi P k)) (f.eval (lo P k)) := by
  induction f with
  | wires A => exact Fits.refl _
  | single i f => exact Fits.uniform f (P i) (decide (k ≤ i))
  | swap i j x y s valid => exact Fits.swap x y P k i j s valid
  | split i x y => exact Fits.expand x y (P i) (decide (k ≤ i))
  | merge i x y => exact Fits.collapse x y (P i) (decide (k ≤ i))
  | start i => exact Fits.create C (P i) (decide (k ≤ i))
  | stop i => exact Fits.erase C (P i) (decide (k ≤ i))
  | assoc A B D => exact Fits.unchanged (Port.shuffle_assoc P k A B D)
  | assocInv A B D => exact Fits.unchanged (Port.shuffle_assoc P k A B D).symm
  | left A => exact Fits.unchanged (Port.shuffle_left P k A)
  | leftInv A => exact Fits.unchanged (Port.shuffle_left P k A).symm
  | right A => exact Fits.unchanged (Port.shuffle_right P k A)
  | rightInv A => exact Fits.unchanged (Port.shuffle_right P k A).symm
  | pair f g ih ik => exact ih.pair ik
  | stack f g ih ik => exact ih.stack ik

theorem separate (f : Diagram A B) (P : Mask) (k : ℤ) :
    f.eval P ≫ (B.shuffle P k).hom =
      (A.shuffle P k).hom ≫ f.eval (hi P k) ⊚ f.eval (lo P k) :=
  f.fits P k

theorem sorted (f : Diagram A B) (P : Mask) (k : ℤ) :
    (A.shuffle P k).inv ≫ f.eval P ≫ (B.shuffle P k).hom =
      f.eval (hi P k) ⊚ f.eval (lo P k) := by
  rw [f.separate, Iso.inv_hom_id_assoc]

end Diagram

end LeanK6.Divisibility.Layering
end

