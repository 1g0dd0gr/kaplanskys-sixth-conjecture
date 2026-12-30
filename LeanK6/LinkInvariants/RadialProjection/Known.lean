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

public import LeanK6.LinkInvariants.RadialProjection.Root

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

theorem all_zone (h : Thin b ε es) (he : e ∈ es) (A : Leg m) :
    Zone (arc b ε) A (level b ε e) := by
  have z := level_pos (h.transcript.checked _ he) ε
  unfold Zone
  rw [arc_bot,arc_top]
  exact ⟨by linarith [reach_one h.pos (botIndex A)], (h.below e he).trans_le (reach_one h.pos _)⟩

theorem at_left (h : Thin b ε es) (e : Event m) :
    atY (arc b ε) (rise e.left) (level b ε e) = arc b ε (rise e.left) (moment e) :=
  (rising_arc h).eq _ (Ioo_subset_Icc_self (moment_core e)) rfl

theorem at_right (h : Thin b ε es) (he : e ∈ es) :
    atY (arc b ε) (rise e.right) (level b ε e) = arc b ε (rise e.right) (moment e) :=
  (rising_arc h).eq _ (Ioo_subset_Icc_self (moment_core e))
    (center_tie (h.transcript.checked e he) ε).2.symm

theorem known_meet (h : Thin b ε es) (he : e ∈ es) :
    Meet (arc b ε) (rise e.left) (rise e.right) (level b ε e) := by
  refine ⟨all_zone h he _,all_zone h he _,?_⟩
  rw [at_left h,at_right h he]
  exact (center_tie (h.transcript.checked e he) ε).1

theorem known_rank (h : Thin b ε es) (he : e ∈ es) (A : Leg m) :
    before b e A ↔
      atY (arc b ε) A (level b ε e) 0 < atY (arc b ε) (rise e.left) (level b ε e) 0 := by
  rw [at_left h]
  have q := (rising_arc h).present (all_zone h he A)
  exact before_iff h he q.1 q.2

theorem other_ne (h : Thin b ε es) (he : e ∈ es) (p : A ≠ rise e.left) (q : A ≠ rise e.right) :
    atY (arc b ε) A (level b ε e) 0 ≠ atY (arc b ε) (rise e.left) (level b ε e) 0 := by
  intro x
  rw [at_left h] at x
  have r := (rising_arc h).present (all_zone h he A)
  cases A with
  | fall i => exact (lt_asymm (left_neg _ _ _ r.1) ((right_pos b ε e.left (moment_core e)).trans_eq x.symm)).elim
  | rise i =>
    have y := wave_same (b := quick b) (i := i) (j := e.left)
      (Ioo_subset_Icc_self r.1) (Ioo_subset_Icc_self (moment_core e)) h.pos ⟨x,r.2⟩
    have w := y.2
    rw [y.1,quick_event,quick_event] at w
    have t := (h.transcript.checked _ he).unique i e.left (fun k => p (congrArg rise k)) w
    exact t.elim (fun a => p (congrArg rise a.1)) (fun a => q (congrArg rise a.1))

theorem follows_span (h : Thin b ε es) (he : e ∈ es)
    (w : Follows l F (arc b ε)) (k : Tracks l F (arc b ε)) :
    ∃ a d, level b ε e ∈ Ioo a d ∧
      ∀ᶠ i in l, Span (F i) (rise e.left) (rise e.right) a d := by
  have t := h.transcript.checked _ he
  have u : pick (arc b ε) (rise e.left) (level b ε e) = moment e :=
    (rising_arc h).at_unique _ (Ioo_subset_Icc_self (moment_core e))
  have v : pick (arc b ε) (rise e.right) (level b ε e) = moment e := by
    have q : level b ε e = arc b ε (rise e.right) (moment e) 1 := (center_tie t ε).2
    rw [q]
    exact (rising_arc h).at_unique _ (Ioo_subset_Icc_self (moment_core e))
  apply span w k (all_zone h he _) (all_zone h he _) (leanAt (moment e))
  · rw [u]
    exact (center_slopes h.smooth t h.pos).1
  · rw [v]
    exact (center_slopes h.smooth t h.pos).2

end LeanK6.Divisibility.Radial
end

