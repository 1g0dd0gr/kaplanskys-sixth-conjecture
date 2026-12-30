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

public import LeanK6.LinkInvariants.IsotopyDiagrams.Cross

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

variable {A B E F X Y Z : Ends C}

def Glides (A B : Ends C) (f : flatten A ⟶ flatten B) : Prop :=
  ∀ (s : Bool) (E : Ends C),
    (f ⊛ 𝟙 (flatten E)) ≫ cross s B E = cross s A E ≫ (𝟙 (flatten E) ⊛ f)

theorem reversed (f : a ⟶ b) {j : b ⟶ a} (l : f ≫ j = 𝟙 a) (r : j ≫ f = 𝟙 b)
    (p : a*x ⟶ x*a) (q : b*x ⟶ x*b) (h : (f ⊛ 𝟙 x) ≫ q = p ≫ (𝟙 x ⊛ f)) :
    (j ⊛ 𝟙 x) ≫ p = q ≫ (𝟙 x ⊛ j) := by
  calc
    _ = (j ⊛ 𝟙 x) ≫ p ≫ (𝟙 x ⊛ f) ≫ (𝟙 x ⊛ j) := by
      rw [pad_left,l,side_both,Category.comp_id]
    _ = _ := by
      rw [← Category.assoc p,← h,← Category.assoc,← Category.assoc,pad_right,r,side_both,
        Category.id_comp]

theorem flip_square (f : a ⟶ b) {p : a*x ⟶ x*a} {q : b*x ⟶ x*b} {r : x*a ⟶ a*x}
    {t : x*b ⟶ b*x} (i : r ≫ p = 𝟙 (x*a)) (j : q ≫ t = 𝟙 (b*x))
    (e : (f ⊛ 𝟙 x) ≫ q = p ≫ (𝟙 x ⊛ f)) :
    (𝟙 x ⊛ f) ≫ t = r ≫ (f ⊛ 𝟙 x) := by
  calc
    _ = r ≫ p ≫ (𝟙 x ⊛ f) ≫ t := by rw [← Category.assoc,i,Category.id_comp]
    _ = _ := by rw [← Category.assoc p,← e,Category.assoc,j,Category.comp_id]

theorem horizontal (f : a ⟶ b) (g : c ⟶ d)
    {p : a*x ⟶ x*a} {q : b*x ⟶ x*b} {r : c*x ⟶ x*c} {t : d*x ⟶ x*d}
    (i : (f ⊛ 𝟙 x) ≫ q = p ≫ (𝟙 x ⊛ f))
    (j : (g ⊛ 𝟙 x) ≫ t = r ≫ (𝟙 x ⊛ g)) :
    ((f ⊛ g) ⊛ 𝟙 x) ≫ (𝟙 b ⊛ t) ≫ (q ⊛ 𝟙 d) =
      ((𝟙 a ⊛ r) ≫ (p ⊛ 𝟙 c)) ≫ (𝟙 x ⊛ f ⊛ g) := by
  rw [side_assoc,← Category.assoc,side_comp,Category.comp_id,j]
  have k : f ⊛ (r ≫ (𝟙 x ⊛ g)) = (𝟙 a ⊛ r) ≫ (f ⊛ 𝟙 x ⊛ g) := by
    rw [side_comp,Category.id_comp]
  rw [k,Category.assoc,Category.assoc,← side_assoc f,← side_assoc (𝟙 x),
    side_comp,side_comp,i,Category.comp_id,Category.id_comp]

theorem vertical (f : a ⟶ b)
    {p : a*x ⟶ x*a} {q : b*x ⟶ x*b} {r : a*y ⟶ y*a} {t : b*y ⟶ y*b}
    (i : (f ⊛ 𝟙 x) ≫ q = p ≫ (𝟙 x ⊛ f))
    (j : (f ⊛ 𝟙 y) ≫ t = r ≫ (𝟙 y ⊛ f)) :
    (f ⊛ 𝟙 (x*y)) ≫ (q ⊛ 𝟙 y) ≫ (𝟙 x ⊛ t) =
      ((p ⊛ 𝟙 y) ≫ (𝟙 x ⊛ r)) ≫ (𝟙 (x*y) ⊛ f) := by
  rw [pad_pair,pad_right_assoc,i,← pad_right,Category.assoc,pad_mix, pad_left,j,
    ← pad_left,← pair_pad,Category.assoc]

end LeanK6.Divisibility.Movies
end

