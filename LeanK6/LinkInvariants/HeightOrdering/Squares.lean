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
public import LeanK6.LinkInvariants.HeightOrdering.Shuffle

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

variable {a b c d e f s t u v w x y z : Row C}

def Fits (p : a ≅ b*c) (q : x ≅ y*z) (F : a ⟶ x) (G : b ⟶ y) (H : c ⟶ z) : Prop :=
  F ≫ q.hom = p.hom ≫ G ⊚ H

namespace Fits

theorem refl (p : a ≅ b*c) : Fits p p (𝟙 _) (𝟙 _) (𝟙 _) := by
  rw [Fits, both_id, Category.comp_id, Category.id_comp]

theorem stack {p : a ≅ b*c} {q : x ≅ y*z} {r : d ≅ e*f}
    {F : a ⟶ x} {G : b ⟶ y} {H : c ⟶ z} {U : x ⟶ d} {V : y ⟶ e} {W : z ⟶ f}
    (h : Fits p q F G H) (k : Fits q r U V W) :
    Fits p r (F ≫ U) (G ≫ V) (H ≫ W) := by
  unfold Fits at *
  rw [Category.assoc, k, ← Category.assoc, h, Category.assoc, both_comp]

theorem pair {p : a ≅ b*c} {q : x ≅ y*z} {r : d ≅ e*f} {l : u ≅ v*w}
    {F : a ⟶ x} {G : b ⟶ y} {H : c ⟶ z} {U : d ⟶ u} {V : e ⟶ v} {W : f ⟶ w}
    (h : Fits p q F G H) (k : Fits r l U V W) :
    Fits (knit p r) (knit q l) (F ⊚ U) (G ⊚ V) (H ⊚ W) := by
  unfold Fits at *
  rw [knit_hom, knit_hom, ← Category.assoc, both_comp, h, k, ← both_comp,
    Category.assoc, Category.assoc, middle_natural]

theorem uniform (F : a ⟶ b) (p h : Bool) :
    Fits (liftAtom a p h) (liftAtom b p h)
      (choose F p) (choose F (p && h)) (choose F (p && !h)) := by
  cases p <;> cases h <;> simp [Fits, liftAtom, choose, keep]
  · exact (both_nil _).symm
  · exact (both_nil _).symm
  · exact (nil_both F).symm
  · exact (both_nil F).symm

theorem crossing (a b : Row C) (s p q h k : Bool)
    (h₁ : h = true → k = false → s = true) (h₂ : h = false → k = true → s = false) :
    Fits (knit (liftAtom a p h) (liftAtom b q k)) (knit (liftAtom b q k) (liftAtom a p h))
      (cross s (keep a p) (keep b q))
      (cross s (keep a (p && h)) (keep b (q && k)))
      (cross s (keep a (p && !h)) (keep b (q && !k))) := by
  cases p <;> cases q <;> cases h <;> cases k <;>
    simp [Fits, knit_hom, liftAtom, keep, middle, cross_nil, nil_cross] at *
  all_goals
    repeat first | erw [both_id] | erw [Category.id_comp] | erw [Category.comp_id]
  · subst s
    rfl
  · subst s
    exact cancel true a b

theorem swap (a b : Row C) (P : Mask) (k i j : ℤ) (s : Bool) (h : HigherOver i j s) :
    Fits (Port.shuffle P k (.join (.atom i a) (.atom j b)))
      (Port.shuffle P k (.join (.atom j b) (.atom i a)))
      (cross s (keep a (P i)) (keep b (P j)))
      (cross s (keep a (hi P k i)) (keep b (hi P k j)))
      (cross s (keep a (lo P k i)) (keep b (lo P k j))) := by
  refine crossing _ _ _ _ _ (decide (k ≤ i)) (decide (k ≤ j)) ?_ ?_
  · simp only [decide_eq_true_eq, decide_eq_false_iff_not]
    intro hl hr
    exact (h (by omega)).mpr (by omega)
  · simp only [decide_eq_true_eq, decide_eq_false_iff_not]
    intro hl hr
    cases hs : s
    · rfl
    · exact (show False by have := (h (by omega)).mp hs; omega).elim

end Fits

def expand (a b : Row C) : ∀ p, keep (a*b) p ⟶ keep a p * keep b p
  | true => 𝟙 (a*b)
  | false => 𝟙 1

def collapse (a b : Row C) : ∀ p, keep a p * keep b p ⟶ keep (a*b) p
  | true => 𝟙 (a*b)
  | false => 𝟙 1

def create : ∀ p, (1 : Row C) ⟶ keep 1 p
  | true => 𝟙 1
  | false => 𝟙 1

def erase : ∀ p, keep 1 p ⟶ (1 : Row C)
  | true => 𝟙 1
  | false => 𝟙 1

theorem Fits.expand (a b : Row C) (p h : Bool) :
    Fits (liftAtom (a*b) p h) (knit (liftAtom a p h) (liftAtom b p h))
      (expand a b p) (expand a b (p && h)) (expand a b (p && !h)) := by
  cases p <;> cases h <;>
    simp [Fits, knit_hom, liftAtom, keep, middle, cross_nil, nil_cross]
  all_goals
    repeat first | erw [both_id] | erw [Category.id_comp]
    rfl

theorem Fits.collapse (a b : Row C) (p h : Bool) :
    Fits (knit (liftAtom a p h) (liftAtom b p h)) (liftAtom (a*b) p h)
      (collapse a b p) (collapse a b (p && h)) (collapse a b (p && !h)) := by
  cases p <;> cases h <;>
    simp [Fits, knit_hom, liftAtom, keep, middle, cross_nil, nil_cross]
  all_goals
    repeat first | erw [both_id] | erw [Category.id_comp]
    rfl

theorem Fits.create (C : Type) (p h : Bool) :
    Fits (b := 1) (c := 1) (Iso.refl (1 : Row C)) (liftAtom 1 p h)
      (create p) (create (p && h)) (create (p && !h)) := by
  cases p <;> cases h <;>
    simp [Fits, liftAtom, keep] <;> erw [both_id] <;> rfl

theorem Fits.erase (C : Type) (p h : Bool) :
    Fits (y := 1) (z := 1) (liftAtom (1 : Row C) p h) (Iso.refl 1)
      (erase p) (erase (p && h)) (erase (p && !h)) := by
  cases p <;> cases h <;>
    simp [Fits, liftAtom, keep] <;> erw [both_id] <;> rfl

end LeanK6.Divisibility.Layering
end

