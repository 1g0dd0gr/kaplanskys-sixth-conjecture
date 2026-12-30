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
public import LeanK6.LinkInvariants.HeightOrdering.Diagram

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

variable {a b c d u v w x : Row C}

structure Matches (f : a ⟶ b) (g : c ⟶ d) : Prop where
  src : a = c
  tgt : b = d
  heq : HEq f g

namespace Matches

variable {f : a ⟶ b} {g : c ⟶ d}

@[refl] theorem refl (t : a ⟶ b) : Matches t t := ⟨rfl,rfl,HEq.rfl⟩

theorem of_eq {t : a ⟶ b} (h : f = t) : Matches f t := ⟨rfl,rfl,heq_of_eq h⟩

theorem eq {t : a ⟶ b} (h : Matches f t) : f = t := eq_of_heq h.heq

theorem id (h : a = b) : Matches (𝟙 a) (𝟙 b) := by subst b; rfl

@[symm] theorem symm (h : Matches f g) : Matches g f := ⟨h.src.symm, h.tgt.symm, h.heq.symm⟩

theorem trans {t : u ⟶ v} (h : Matches f g) (k : Matches g t) :
    Matches f t := ⟨h.src.trans k.src, h.tgt.trans k.tgt, h.heq.trans k.heq⟩

theorem pair {i : u ⟶ v} {j : w ⟶ x} (h : Matches f g) (k : Matches i j) :
    Matches (f ⊚ i) (g ⊚ j) := by
  rcases h with ⟨rfl,rfl,h⟩
  rcases k with ⟨rfl,rfl,k⟩
  rw [eq_of_heq h, eq_of_heq k]

theorem stack {i : b ⟶ u} {j : d ⟶ v} (h : Matches f g) (k : Matches i j) :
    Matches (f ≫ i) (g ≫ j) := by
  rcases h with ⟨rfl,rfl,h⟩
  rcases k with ⟨_,rfl,k⟩
  rw [eq_of_heq h,eq_of_heq k]

theorem id_comp {i : b ⟶ u} (h : Matches f (𝟙 c)) (k : Matches i g) :
    Matches (f ≫ i) g :=
  (h.stack k).trans (.of_eq (Category.id_comp g))

theorem comp_id {i : b ⟶ u} (h : Matches f g) (k : Matches i (𝟙 d)) :
    Matches (f ≫ i) g :=
  (h.stack k).trans (.of_eq (Category.comp_id g))

theorem both_id {i : u ⟶ v} (h : Matches f (𝟙 c)) (k : Matches i (𝟙 d)) :
    Matches (f ⊚ i) (𝟙 (c*d)) :=
  (h.pair k).trans (.of_eq (Braiding.both_id c d))

theorem cast {i : a ⟶ b} {j : c ⟶ d} (h : Matches f g)
    (k : Matches i j) : f = i ↔ g = j := by
  constructor
  · rintro rfl
    exact (h.symm.trans k).eq
  · rintro rfl
    exact (h.trans k.symm).eq

end Matches

theorem Matches.square {f : a ⟶ b} {g : c ⟶ d} (h : Matches f g)
    (hs : a = c) (ht : b = d) :
    f ≫ (eqToIso ht).hom = (eqToIso hs).hom ≫ g := by
  subst c d
  rw [h.eq]
  simp

theorem Matches.id_target {f : a ⟶ b} (h : Matches f (𝟙 c)) :
    Matches f (𝟙 a) := h.trans (.id h.src.symm)

end LeanK6.Divisibility.Layering
end

