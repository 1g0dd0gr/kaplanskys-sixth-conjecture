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

public import LeanK6.LinkInvariants.IsotopyDiagrams.Pair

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

def cup (i : End C) : (1 : Row C) ⟶ pin i * pin (flip i) := act (.cup i)
def cap (i : End C) : pin (flip i) * pin i ⟶ (1 : Row C) := act (.cap i)
def crossing (s : Bool) (i j : End C) : pin i * pin j ⟶ pin j * pin i :=
  act (.cross s i j)

@[reassoc] theorem cancel_atom (s : Bool) (i j : End C) :
    crossing s i j ≫ crossing (!s) j i = 𝟙 (pin i * pin j) :=
  Quot.sound (Agrees.move (.cancel s i j))

@[reassoc] theorem cancel_back (s : Bool) (i j : End C) :
    crossing (!s) i j ≫ crossing s j i = 𝟙 (pin i * pin j) := by
  simpa only [Bool.not_not] using cancel_atom (!s) i j

@[reassoc] theorem triple (i j k : End C) :
    (crossing true i j ⊛ 𝟙 (pin k)) ≫ (𝟙 (pin j) ⊛ crossing true i k) ≫
      (crossing true j k ⊛ 𝟙 (pin i)) =
    (𝟙 (pin i) ⊛ crossing true j k) ≫ (crossing true i k ⊛ 𝟙 (pin j)) ≫
      (𝟙 (pin k) ⊛ crossing true i j) := by
  simp only [side_id,id_side]
  exact Quot.sound (Agrees.move (.triple i j k))

@[reassoc] theorem below (s : Bool) (i j : End C) :
    (cup i ⊛ 𝟙 (pin j)) ≫ (𝟙 (pin i) ⊛ crossing s (flip i) j) =
    (𝟙 (pin j) ⊛ cup i) ≫ (crossing (!s) j i ⊛ 𝟙 (pin (flip i))) := by
  rw [side_id,id_side,id_side,side_id]
  exact Quot.sound (Agrees.move (.below s i j))

@[reassoc] theorem above (s : Bool) (i j : End C) :
    (crossing s (flip i) j ⊛ 𝟙 (pin i)) ≫ (𝟙 (pin j) ⊛ cap i) =
    (𝟙 (pin (flip i)) ⊛ crossing (!s) j i) ≫ (cap i ⊛ 𝟙 (pin j)) := by
  rw [side_id,id_side,id_side,side_id]
  exact Quot.sound (Agrees.move (.above s i j))

@[reassoc] theorem snake (i : End C) :
    (cup i ⊛ 𝟙 (pin i)) ≫ (𝟙 (pin i) ⊛ cap i) = 𝟙 (pin i) := by
  rw [side_id,id_side]
  exact Quot.sound (Agrees.move (.straighten i))

@[reassoc] theorem snake' (i : End C) :
    (𝟙 (pin (flip i)) ⊛ cup i) ≫ (cap i ⊛ 𝟙 (pin (flip i))) = 𝟙 (pin (flip i)) := by
  rw [side_id,id_side]
  exact Quot.sound (Agrees.move (.straighten' i))

@[reassoc] theorem hook (s : Bool) (i : C) :
    cup (i,true) ≫ crossing s (i,true) (i,false) = cup (i,false) :=
  Quot.sound (Agrees.move (.hook s i))

@[reassoc] theorem hook' (s : Bool) (i : C) :
    cup (i,false) ≫ crossing s (i,false) (i,true) = cup (i,true) := by
  erw [← hook (!s) i,Category.assoc,cancel_back,Category.comp_id]

end LeanK6.Divisibility.Movies
end

