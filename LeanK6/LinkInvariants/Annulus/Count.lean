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

public import LeanK6.LinkInvariants.Annulus.Order

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Annulus
open SpatialBraid LinkLimit LinkApprox Framing LeanK6.Statements.Links
open LeanK6.ColoredSpheres.Braid LeanK6.PeriodMaps.Sphere.Geo
open Set Filter Topology Function
open scoped Classical ContDiff Real
variable {m n : ℕ} {g : Equiv.Perm (Fin m)} {b : Travel g} {i j : Fin m}
    {s t u r a d ε : ℝ} {I J C : Type*} {l : Filter I} {D : Type}
open Leg
variable {es : List (Event m)} {e f : Event m} {A B : Leg m}

theorem leg_card (P : Leg m → Prop) :
    Nat.card {a // P a} =
      Nat.card {i // P (fall i)} + Nat.card {i // P (rise i)} := by
  let f : {i // P (fall i)} ⊕ {i // P (rise i)} → {a // P a}
    | .inl i => ⟨fall i.val,i.property⟩
    | .inr i => ⟨rise i.val,i.property⟩
  let k : {a // P a} → {i // P (fall i)} ⊕ {i // P (rise i)}
    | ⟨.fall i,h⟩ => .inl ⟨i,h⟩
    | ⟨.rise i,h⟩ => .inr ⟨i,h⟩
  rw [← Nat.card_sum]
  exact Nat.card_congr ⟨k,f,by rintro ⟨_|_,h⟩ <;> rfl,by rintro (_|_) <;> rfl⟩

theorem count_outside (i : Fin m) : Nat.card {a // outside i a} = Tokens.position i := by
  rw [leg_card]
  change Nat.card (Set.Ioi i) + Nat.card {j : Fin m // False} = _
  rw [Nat.card_eq_fintype_card,Fintype.card_Ioi,Fin.card_Ioi]
  simp [Tokens.position,Nat.card_eq_fintype_card]
  omega

theorem ordered_at (h : Crossing b e) :
    ∃ p : Equiv.Perm (Fin m), ∀ i, i < e.letter.edge.l ↔ before b e (rise (p i)) := by
  obtain ⟨p,hl,hr,hp⟩ := h.strands
  refine ⟨p,fun i => ?_⟩
  by_cases f : i = e.letter.edge.l
  · rw [f,hl]
    exact iff_of_false (lt_irrefl _) (before_left h)
  by_cases g : i = e.letter.edge.r
  · rw [g,hr]
    exact iff_of_false e.letter.edge.lt.not_gt (before_right h)
  change i.val < e.letter.edge.i ↔ ((b e.time).val (p i)).re < e.letter.edge.i + 1/2
  rw [hp i f g]
  change i.val < e.letter.edge.i ↔ (i.val : ℝ) < e.letter.edge.i + 1/2
  have d : i.val ≠ e.letter.edge.i := fun he => f (Fin.ext he)
  constructor
  · intro w
    linarith [Nat.cast_lt (α := ℝ) |>.mpr w]
  · intro w
    by_contra! n
    have z : e.letter.edge.i + 1 ≤ i.val := by omega
    have v : (e.letter.edge.i : ℝ) + 1 ≤ i.val := by exact_mod_cast z
    linarith

theorem count_before (h : Crossing b e) :
    Nat.card {a // before b e a} = m + e.letter.edge.i := by
  obtain ⟨p,hp⟩ := ordered_at h
  rw [leg_card]
  have q : Nat.card (Set.Iio e.letter.edge.l) = Nat.card {i // before b e (rise i)} :=
    Nat.card_congr (p.subtypeEquiv hp)
  rw [← q]
  change Nat.card {i : Fin m // True} + Nat.card (Set.Iio e.letter.edge.l) = _
  simp [Nat.card_eq_fintype_card,Fin.card_Iio,Edge.l]

end LeanK6.Divisibility.Annulus
end

