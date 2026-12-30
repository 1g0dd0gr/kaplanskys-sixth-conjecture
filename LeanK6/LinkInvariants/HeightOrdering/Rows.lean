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
public import LeanK6.LinkInvariants.Braiding.Exchange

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

abbrev Mask := ℤ → Bool

def allDepths : Mask := fun _ => true

def noDepths : Mask := fun _ => false

def only (z : ℤ) : Mask := fun d => decide (d = z)

def hi (P : Mask) (z : ℤ) : Mask := fun d => P d && decide (z ≤ d)

def lo (P : Mask) (z : ℤ) : Mask := fun d => P d && !decide (z ≤ d)

def HigherOver (i j : ℤ) (over : Bool) : Prop := i ≠ j → (over = true ↔ i > j)

inductive Port (C : Type) where
  | empty
  | atom (z : ℤ) (x : Row C)
  | join (a b : Port C)

namespace Port

def view : Port C → Mask → Row C
  | .empty, _ => 1
  | .atom z x, P => if P z then x else 1
  | .join a b, P => a.view P * b.view P

abbrev full (a : Port C) := a.view allDepths

def levels : Port C → List ℤ
  | .empty => []
  | .atom z _ => [z]
  | .join a b => a.levels ++ b.levels

theorem view_congr (a : Port C) {P Q : Mask} (h : ∀ z ∈ a.levels, P z = Q z) :
    a.view P = a.view Q := by
  induction a with
  | empty => rfl
  | atom z x => rw [view, view, h z (by simp [levels])]
  | join a b ia ib =>
    rw [view, view, ia (fun z hz => h z (List.mem_append_left _ hz)),
      ib (fun z hz => h z (List.mem_append_right _ hz))]

theorem view_none (a : Port C) : a.view noDepths = 1 := by
  induction a with
  | empty | atom => rfl
  | join a b ia ib => rw [view, ia, ib]; rfl

end Port

variable {a b c d x y z w : Row C}

@[elab_without_expected_type]
def pairIso (f : a ≅ b) (g : c ≅ d) : a*c ≅ b*d where
  hom := f.hom ⊚ g.hom
  inv := f.inv ⊚ g.inv
  hom_inv_id := by rw [both_comp, Iso.hom_inv_id, Iso.hom_inv_id, both_id]
  inv_hom_id := by rw [both_comp, Iso.inv_hom_id, Iso.inv_hom_id, both_id]

def crossIso (s : Bool) (a b : Row C) : a*b ≅ b*a where
  hom := cross s a b
  inv := cross (!s) b a
  hom_inv_id := cancel s a b
  inv_hom_id := undo_cross s b a

def middle (a b c d : Row C) : a*b*(c*d) ⟶ a*c*(b*d) :=
  𝟙 a ⊚ cross false b c ⊚ 𝟙 d

def middleIso (a b c d : Row C) : a*b*(c*d) ≅ a*c*(b*d) :=
  pairIso (Iso.refl a) (pairIso (crossIso false b c) (Iso.refl d))

theorem middle_natural (f : a ⟶ x) (g : b ⟶ y) (h : c ⟶ z) (k : d ⟶ w) :
    ((f ⊚ g) ⊚ h ⊚ k) ≫ middle x y z w =
      middle a b c d ≫ (f ⊚ h) ⊚ g ⊚ k := by
  unfold middle
  erw [both_assoc, both_assoc f h, ← both_assoc g, ← both_assoc h,
    both_comp, both_comp, both_comp, both_comp, natural]
  simp only [Category.id_comp, Category.comp_id]

theorem middle_left (a b d : Row C) : middle a b 1 d = 𝟙 (a*b*d) := by
  unfold middle
  erw [cross_nil, both_id, both_id]
  rfl

theorem middle_right (a c d : Row C) : middle a 1 c d = 𝟙 (a*c*d) := by
  unfold middle
  erw [nil_cross, both_id, both_id]
  rfl

theorem middle_swap (b c : Row C) : middle 1 b c 1 = cross false b c := by
  unfold middle
  rw [nil_both, both_nil]

theorem middle_second (a b c d e : Row C) :
    middle a (b*c) d e = middle (a*b) c d e ≫ middle a b d (c*e) := by
  unfold middle
  rw [cross_left, ← pad_right, ← pad_left]
  erw [pair_pad, pad_pair, pad_mix]

theorem middle_third (a b c d e : Row C) :
    middle a b (c*d) e = middle a b c (d*e) ≫ middle (a*c) b d e := by
  unfold middle
  rw [cross_right, ← pad_right, ← pad_left]
  erw [pair_pad, pad_pair, pad_mix]

theorem front_middle (w a b c d : Row C) :
    𝟙 w ⊚ middle a b c d = middle (w*a) b c d := (pair_pad w a _).symm

theorem back_middle (a b c d w : Row C) :
    middle a b c d ⊚ 𝟙 w = middle a b c (d*w) := by
  unfold middle
  rw [pad_mix, pad_pair]

theorem middle_parallel (a b c d e f : Row C) :
    middle a b c (d*(e*f)) ≫ middle (a*c*b) d e f =
      middle (a*b*c) d e f ≫ middle a b c (e*(d*f)) := by
  have h := interchange (𝟙 a ⊚ cross false b c) (cross false d e ⊚ 𝟙 f)
  erw [pad_mix, pad_mix] at h
  exact h

theorem middle_assoc (a b c d e f : Row C) :
    (middle a b c d ⊚ 𝟙 (e*f)) ≫ middle (a*c) (b*d) e f =
      (𝟙 (a*b) ⊚ middle c d e f) ≫ middle a b (c*e) (d*f) := by
  rw [back_middle, front_middle, middle_second, middle_third,
    ← Category.assoc, ← Category.assoc, middle_parallel]

end LeanK6.Divisibility.Layering
end

