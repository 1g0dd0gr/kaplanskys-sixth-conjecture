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
public import LeanK6.LinkInvariants.HeightOrdering.Matches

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

open Filter

def band (l : ℤ) (n : ℕ) : Mask := fun d => decide (l ≤ d ∧ d < l+n)

def wide (n : ℕ) : Mask := band (-(n : ℤ)) (2*n+1)

theorem band_zero (l : ℤ) : band l 0 = noDepths := by
  funext d
  apply Bool.eq_iff_iff.mpr
  simp [band, noDepths]

theorem band_hi (l : ℤ) (n : ℕ) :
    hi (band l (n+1)) (l+n) = only (l+n) := by
  funext d
  apply Bool.eq_iff_iff.mpr
  simp only [hi, band, only, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem band_lo (l : ℤ) (n : ℕ) :
    lo (band l (n+1)) (l+n) = band l n := by
  funext d
  apply Bool.eq_iff_iff.mpr
  simp [lo, band]
  omega

theorem wide_true (i : ℤ) : ∀ᶠ n in atTop, wide n i = true := by
  filter_upwards [eventually_ge_atTop i.natAbs] with n hn
  simp only [wide, band, decide_eq_true_eq]
  omega

theorem Port.large (A : Port C) : ∀ᶠ n in atTop, A.view (wide n) = A.full := by
  induction A with
  | empty => exact Eventually.of_forall fun _ => rfl
  | atom i x =>
    filter_upwards [wide_true i] with n hn
    rw [view, hn]
    rfl
  | join A B ia ib =>
    filter_upwards [ia, ib] with n hn hm
    rw [view, hn, hm]
    rfl

namespace Diagram

variable {A B : Port C}

theorem none (f : Diagram A B) : Matches (f.eval noDepths) (𝟙 (1 : Row C)) := by
  induction f with
  | wires A | left A | right A | leftInv A | rightInv A => exact Matches.id A.view_none
  | assoc A B D | assocInv A B D =>
    exact Matches.id ((A.join B).join D).view_none
  | single | split | merge | start | stop => rfl
  | swap _ _ _ _ s => exact Matches.of_eq (nil_cross s (1 : Row C))
  | pair _ _ ih ik => exact ih.both_id ik
  | stack _ _ ih ik => exact ih.id_comp ik

theorem large (f : Diagram A B) :
    ∀ᶠ n in atTop, Matches (f.eval (wide n)) f.full := by
  induction f with
  | wires A | left A | right A | leftInv A | rightInv A =>
    exact A.large.mono fun _ h => Matches.id h
  | assoc A B D | assocInv A B D =>
    exact ((A.join B).join D).large.mono fun _ h => Matches.id h
  | single i f =>
    filter_upwards [wide_true i] with n hn
    change Matches (choose f (wide n i)) f
    rw [hn]
    rfl
  | swap i j x y s _ =>
    filter_upwards [wide_true i, wide_true j] with n hn hm
    change Matches (cross s (keep x (wide n i)) (keep y (wide n j))) (cross s x y)
    rw [hn, hm]
    rfl
  | split i x y =>
    filter_upwards [wide_true i] with n hn
    change Matches (expand x y (wide n i)) (𝟙 (x*y))
    rw [hn]
    rfl
  | merge i x y =>
    filter_upwards [wide_true i] with n hn
    change Matches (collapse x y (wide n i)) (𝟙 (x*y))
    rw [hn]
    rfl
  | start i =>
    filter_upwards [wide_true i] with n hn
    change Matches (create (C := C) (wide n i)) (𝟙 (1 : Row C))
    rw [hn]
    rfl
  | stop i =>
    filter_upwards [wide_true i] with n hn
    change Matches (erase (C := C) (wide n i)) (𝟙 (1 : Row C))
    rw [hn]
    rfl
  | pair _ _ ih ik =>
    filter_upwards [ih, ik] with n hn hm
    exact hn.pair hm
  | stack _ _ ih ik =>
    filter_upwards [ih, ik] with n hn hm
    exact hn.stack hm

end Diagram

end LeanK6.Divisibility.Layering
end

