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
public import LeanK6.LinkInvariants.HeightOrdering.Rows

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

def keep (r : Row C) (p : Bool) : Row C := if p then r else 1

def choose (f : a ⟶ b) : ∀ p, keep a p ⟶ keep b p
  | true => f
  | false => 𝟙 1

def liftAtom (r : Row C) : ∀ p h : Bool, keep r p ≅ keep r (p && h) * keep r (p && !h)
  | false, _ => Iso.refl _
  | true, true => Iso.refl _
  | true, false => Iso.refl _

def knit (f : a ≅ b*c) (g : x ≅ y*z) : a*x ≅ b*y*(c*z) :=
  pairIso f g ≪≫ middleIso b c y z

theorem knit_hom (f : a ≅ b*c) (g : x ≅ y*z) :
    (knit f g).hom = (f.hom ⊚ g.hom) ≫ middle b c y z := rfl

theorem knit_assoc (p : a ≅ b*c) (q : x ≅ y*z) (r : d ≅ e*f) :
    (knit (knit p q) r).hom = (knit p (knit q r)).hom := by
  simp only [knit_hom]
  have hl := both_comp (p.hom ⊚ q.hom) r.hom (middle b c y z) (𝟙 (e*f))
  have hr := both_comp p.hom (q.hom ⊚ r.hom) (𝟙 (b*c)) (middle y z e f)
  rw [Category.comp_id] at hl hr
  erw [← hl, ← hr, Category.assoc, Category.assoc, middle_assoc b c y z e f,
    both_assoc p.hom q.hom r.hom]
  
theorem knit_left (g : x ≅ y*z) :
    (knit (b := 1) (c := 1) (Iso.refl 1) g).hom = g.hom := by
  erw [knit_hom, middle_right, Category.comp_id, nil_both]

theorem knit_right (f : a ≅ b*c) :
    (knit (y := 1) (z := 1) f (Iso.refl 1)).hom = f.hom := by
  erw [knit_hom, middle_left, Category.comp_id, both_nil]

namespace Port

def shuffle (P : Mask) (k : ℤ) : ∀ A : Port C, A.view P ≅ A.view (hi P k) * A.view (lo P k)
  | .empty => Iso.refl _
  | .atom z x => liftAtom x (P z) (decide (k ≤ z))
  | .join A B => knit (shuffle P k A) (shuffle P k B)

theorem shuffle_join (P : Mask) (k : ℤ) (A B : Port C) :
    (shuffle P k (A.join B)).hom =
      ((shuffle P k A).hom ⊚ (shuffle P k B).hom) ≫
        middle (A.view (hi P k)) (A.view (lo P k)) (B.view (hi P k)) (B.view (lo P k)) := rfl

theorem shuffle_assoc (P : Mask) (k : ℤ) (A B D : Port C) :
    (shuffle P k ((A.join B).join D)).hom = (shuffle P k (A.join (B.join D))).hom :=
  knit_assoc (shuffle P k A) (shuffle P k B) (shuffle P k D)

theorem shuffle_left (P : Mask) (k : ℤ) (A : Port C) :
    (shuffle P k (.join .empty A)).hom = (shuffle P k A).hom :=
  knit_left (shuffle P k A)

theorem shuffle_right (P : Mask) (k : ℤ) (A : Port C) :
    (shuffle P k (.join A .empty)).hom = (shuffle P k A).hom :=
  knit_right (shuffle P k A)

end Port

end LeanK6.Divisibility.Layering
end

