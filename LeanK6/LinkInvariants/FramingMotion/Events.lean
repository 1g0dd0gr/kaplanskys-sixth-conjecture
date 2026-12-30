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

public import LeanK6.LinkInvariants.FramingMotion.Offsets

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.FramingMotion
open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.Framing
open LeanK6.Divisibility.Spatial LeanK6.Divisibility.LinkPosition

variable {A : Type*} {σ : Equiv.Perm A} {x y z X Y Z X' Y' Z' : A → ℝ}
  {v i j : A} {t t' h : ℝ} {P : A → Bool} {b : Bool}

theorem relative_exchange_birth (a : AtMove σ X Y Z t (.birth v i j))
    (a' : AtMove σ X' Y' Z' t' (.birth v j i))
    (hy : y (σ.symm v) ≠ y v) (hh : y v < h)
    (hne : edgeAt σ z y i h ≠ edgeAt σ z y j h)
    (ho : b = true ↔ edgeAt σ z y i h < edgeAt σ z y j h)
    (hi : P i = true) (hj : P j = true) :
    relativeCharge σ y z X Y v - relativeCharge σ y z X' Y' v +
      crossingSign σ Y' P (.cross j i b) = 0 := by
  have hu : up σ Y' j ≠ up σ Y' i := by
    cases a' with
    | birth _ _ _ e p hl hr _ => rw [p.up_birth e hl hr]; simp
  rw [relativeCharge_birth_at z a hy hh,relativeCharge_birth_at z a' hy hh,
    opposite_crossing hu hj hi]
  rcases lt_or_gt_of_ne hne with h|h
  · simp [ho.mpr h,h,not_lt.mpr h.le]
  · have hb : b ≠ true := fun e => not_lt.mpr h.le (ho.mp e)
    simp [hb,h,not_lt.mpr h.le]

theorem relative_exchange_death (a : AtMove σ X Y Z t (.death v i j))
    (a' : AtMove σ X' Y' Z' t' (.death v j i))
    (hy : y (σ.symm v) ≠ y v) (hh : h < y v)
    (hne : edgeAt σ z y i h ≠ edgeAt σ z y j h)
    (ho : b = true ↔ edgeAt σ z y j h < edgeAt σ z y i h)
    (hi : P i = true) (hj : P j = true) :
    relativeCharge σ y z X Y v - relativeCharge σ y z X' Y' v +
      crossingSign σ Y' P (.cross i j b) = 0 := by
  have hu : up σ Y' i ≠ up σ Y' j := by
    cases a' with
    | death _ _ _ e p hl hr _ => rw [p.up_death e hl hr]; simp
  rw [relativeCharge_death_at z a hy hh,relativeCharge_death_at z a' hy hh,
    opposite_crossing hu hi hj]
  rcases lt_or_gt_of_ne hne with h|h
  · have hb : b ≠ true := fun e => not_lt.mpr h.le (ho.mp e)
    simp [hb,h,not_lt.mpr h.le]
  · simp [ho.mpr h,h,not_lt.mpr h.le]

variable {C : Type*} {n : ℕ} [NeZero n] {V W : C → Fin n → E3}

theorem local_offsets_sphere [Finite C] (hf : ∀ c, NoFlat (V c))
    (ht : ∀ c t, LinearIndependent ℝ ![roundedDirection (V c) t,roundedField (W c) t]) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ K : C → ℤ, ∀ U B : C → Fin n → E3,
      (∀ c k, dist (U c k) (V c k) < δ) → (∀ c k, dist (B c k) (W c k) < δ) →
      ∀ {L : SphereLink C} {F : SphereFraming L} {S : Stereo} {h : L.Avoids S},
        ProjectedFraming F S h U B → ∀ c, ∑ k, localOffsets K V U (c,k) = F.corrections S h U c := by
  obtain ⟨δ,hδ,K,hK⟩ := local_offsets hf ht
  refine ⟨δ,hδ,K,?_⟩
  intro U B hu hb L F S h hc c
  exact (hK U B hu hb c (hc.component c).regular).trans (hc.winding_eq c)

end LeanK6.Divisibility.FramingMotion
