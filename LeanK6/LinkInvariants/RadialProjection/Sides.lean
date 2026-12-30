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

public import LeanK6.LinkInvariants.RadialProjection.Corners

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Radial
open SpatialBraid LinkLimit LinkApprox Framing LeanK6.Statements.Links
open LeanK6.ColoredSpheres.Braid LeanK6.PeriodMaps.Sphere.Geo
open Set Filter Topology Function Annulus Annulus.Leg
open scoped Classical ContDiff Real
variable {m n : ℕ} {g : Equiv.Perm (Fin m)} {b : Travel g} {i j : Fin m}
    {s t u r a d ε y z : ℝ} {I J C : Type*} {l : Filter I} {k : Filter J}
    {D : Type} {es : List (SpatialBraid.Event m)} {e f : SpatialBraid.Event m} {A B : Leg m}
    {P Q : Leg m → ℝ → E3} {F : I → Leg m → ℝ → E3}

def Side (A : Leg m) : Prop := ∃ j, A = fall j

theorem side_lift (w : Follows l F (arc b ε)) {Y X : I → ℝ}
    (p : Tendsto Y l (𝓝 y)) (q : Tendsto X l (𝓝 0)) (c : Zone (arc b ε) A y) :
    ∀ᶠ i in l, Side A ↔ atY (F i) A (Y i) 0 < X i := by
  have v := coord_limit (w.eval c p) 0
  have t := (w.exact.present c).1
  cases A with
  | rise a =>
    exact (q.eventually_lt v (right_pos _ _ _ t)).mono
      fun _ d => iff_of_false (by simp [Side]) d.not_gt
  | fall a =>
    exact (v.eventually_lt q (left_neg _ _ _ t)).mono fun _ d => iff_of_true ⟨a,rfl⟩ d

theorem low_side (h : Thin b ε es) (w : Follows l F (arc b ε)) (i : Fin m) (A : Leg m)
    (a : i < botIndex A) :
    ∀ᶠ k in l, Side A ↔ atY (F k) A (low (F k) i 1) 0 < low (F k) i 0 := by
  have u := coord_limit (w.fixed (fall i) (-(1/4))) 0
  rw [arc_bot_x] at u
  apply side_lift w (low_limit w i) u
  unfold Zone
  rw [arc_bot,arc_top]
  exact ⟨neg_lt_neg (reach_mono h.pos a),(neg_lt_zero.mpr (Real.exp_pos _)).trans (Real.exp_pos _)⟩

theorem high_side (h : Thin b ε es) (w : Follows l F (arc b ε)) (i : Fin m) (A : Leg m)
    (a : i < topIndex g A) :
    ∀ᶠ k in l, Side A ↔ atY (F k) A (high (F k) i 1) 0 < high (F k) i 0 := by
  have u := coord_limit (w.fixed (fall i) (1/4)) 0
  rw [arc_top_x] at u
  apply side_lift w (high_limit w i) u
  unfold Zone
  rw [arc_bot,arc_top]
  exact ⟨(neg_lt_zero.mpr (Real.exp_pos _)).trans (Real.exp_pos _),reach_mono h.pos a⟩

def CountAt (P : Leg m → ℝ → E3) (S : Leg m → Prop) (y x : ℝ) :=
  ∀ A, S A ↔ Zone P A y ∧ atY P A y 0 < x

theorem side_count {idx : Leg m → Fin m} (p : ∀ j, idx (fall j) = j)
    (u : ∀ A, Zone P A y ↔ i < idx A)
    (v : ∀ A, i < idx A → (Side A ↔ atY P A y 0 < z)) :
    CountAt P (outside i) y z := by
  intro A
  have e : outside i A ↔ i < idx A ∧ Side A := by
    cases A <;> simp [outside,Side,p]
  rw [e,u]
  exact and_congr_right fun h => v A h

theorem low_count (h : Thin b ε es) (w : Follows l F (arc b ε)) (j : ∀ᶠ i in l, Joined g (F i)) :
    ∀ᶠ k in l, ∀ i, CountAt (F k) (outside i) (low (F k) i 1) (low (F k) i 0) := by
  refine eventually_all.mpr fun i => ?_
  have r : ∀ᶠ k in l, ∀ A, i < botIndex A →
      (Side A ↔ atY (F k) A (low (F k) i 1) 0 < low (F k) i 0) := by
    refine eventually_all.mpr fun A => ?_
    by_cases a : i < botIndex A
    · exact (low_side h w _ _ a).mono fun _ t _ => t
    exact Eventually.of_forall fun _ v => (a v).elim
  filter_upwards [r,j,nested h w] with k p g n
  exact side_count (fun _ => rfl) (n.lo g i) p

theorem high_count (h : Thin b ε es) (w : Follows l F (arc b ε)) (j : ∀ᶠ i in l, Joined g (F i)) :
    ∀ᶠ k in l, ∀ i, CountAt (F k) (outside i) (high (F k) i 1) (high (F k) i 0) := by
  refine eventually_all.mpr fun i => ?_
  have r : ∀ᶠ k in l, ∀ A, i < topIndex g A →
      (Side A ↔ atY (F k) A (high (F k) i 1) 0 < high (F k) i 0) := by
    refine eventually_all.mpr fun A => ?_
    by_cases a : i < topIndex g A
    · exact (high_side h w _ _ a).mono fun _ t _ => t
    exact Eventually.of_forall fun _ v => (a v).elim
  filter_upwards [r,j,nested h w] with k p g n
  exact side_count (fun _ => rfl) (n.hi g i) p

end LeanK6.Divisibility.Radial
end

