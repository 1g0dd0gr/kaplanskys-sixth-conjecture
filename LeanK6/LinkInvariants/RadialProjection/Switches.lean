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

public import LeanK6.LinkInvariants.RadialProjection.Known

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

structure Marked (P : Leg m → ℝ → E3) (b : Travel g) (e : Event m) (y : ℝ) : Prop where
  switch : Switch P (rise e.left) (rise e.right) y
  full : ∀ A, Zone P A y
  index : ∀ A, before b e A ↔ atY P A y 0 < atY P (rise e.left) y 0
  sign : atY P (rise e.right) y 2 < atY P (rise e.left) y 2 ↔ e.letter.over = true

theorem follows_lt {X Y : I → ℝ} (p : Tendsto X l (𝓝 s)) (q : Tendsto Y l (𝓝 t)) (e : s ≠ t) :
    ∀ᶠ i in l, X i < Y i ↔ s < t := by
  rcases lt_or_gt_of_ne e with e|e
  · exact (p.eventually_lt q e).mono fun _ h => iff_of_true h e
  exact (q.eventually_lt p e).mono fun _ h => iff_of_false h.not_gt e.not_gt

theorem mark (h : Thin b ε es) (he : e ∈ es) (w : Follows l F (arc b ε)) {Y : I → ℝ}
    (u : Tendsto Y l (𝓝 (level b ε e)))
    (v : ∀ᶠ i in l, Switch (F i) (rise e.left) (rise e.right) (Y i)) :
    ∀ᶠ i in l, Marked (F i) b e (Y i) := by
  have c := h.transcript.checked _ he
  have k := known_meet h he
  have p := w.eval k.first u
  have q := w.eval k.second u
  have g := higher c ε
  rw [← at_left h,← at_right h he] at g
  have z := follows_lt (coord_limit q 2) (coord_limit p 2) g.2
  have all : ∀ᶠ i in l, ∀ A, Zone (F i) A (Y i) :=
    eventually_all.mpr fun A => w.zone (all_zone h he A) u
  have rank : ∀ᶠ i in l, ∀ A, before b e A ↔ atY (F i) A (Y i) 0 < atY (F i) (rise e.left) (Y i) 0 := by
    refine eventually_all.mpr fun A => ?_
    by_cases a : A = rise e.left
    · exact Eventually.of_forall fun _ => by rw [a]; exact iff_of_false (before_left c) (lt_irrefl _)
    by_cases d : A = rise e.right
    · exact v.mono fun _ s => by rw [d]; exact iff_of_false (before_right c) s.tie.symm.not_lt
    exact (follows_lt (coord_limit (w.eval (all_zone h he A) u) 0)
      (coord_limit p 0) (other_ne h he a d)).mono fun _ r => (known_rank h he _).trans r.symm
  filter_upwards [all,rank,z,v] with i ai ri zi vi
  exact ⟨vi,ai,ri,zi.trans g.1⟩

theorem mark_exists (h : Thin b ε es) (he : e ∈ es)
    (w : Follows l F (arc b ε)) (k : Tracks l F (arc b ε)) :
    ∃ Y : I → ℝ, Tendsto Y l (𝓝 (level b ε e)) ∧ ∀ᶠ i in l, Marked (F i) b e (Y i) := by
  obtain ⟨a,d,q,s⟩ := follows_span h he w k
  obtain ⟨r,t,p,g⟩ := follows_span h he ((rising_arc h).constant (pure ()))
    (tracks_constant (smooth_arc h.smooth ε) _)
  obtain ⟨Y,hy,sy⟩ := moving_root w s (show Span (arc b ε) _ _ r t from
    (eventually_pure.mp g)) (known_meet h he) p q
  exact ⟨Y,hy,mark h he w hy (sy.mono fun _ j => j.2)⟩

structure Located (l : Filter I) (F : I → Leg m → ℝ → E3) (b : Travel g) (ε : ℝ)
    (es : List (Event m)) (Y : I → Event m → ℝ) : Prop where
  tends : ∀ e ∈ es, Tendsto (fun i => Y i e) l (𝓝 (level b ε e))
  marked : ∀ᶠ i in l, ∀ e ∈ es, Marked (F i) b e (Y i e)

theorem locate (h : Thin b ε es) (w : Follows l F (arc b ε)) (k : Tracks l F (arc b ε)) :
    ∃ Y, Located l F b ε es Y := by
  have r (e : Event m) : ∃ Y : I → ℝ, e ∈ es → Tendsto Y l (𝓝 (level b ε e)) ∧
      ∀ᶠ i in l, Marked (F i) b e (Y i) := by
    by_cases he : e ∈ es
    · obtain ⟨Y,t,m⟩ := mark_exists h he w k
      exact ⟨Y,fun _ => ⟨t,m⟩⟩
    exact ⟨fun _ => 0,fun e => (he e).elim⟩
  choose Y y using r
  exact ⟨fun i e => Y e i,fun e he => (y e he).1,
    (eventually_all_finite (List.finite_toSet es)).mpr (fun e he => (y e he).2)⟩

end LeanK6.Divisibility.Radial
end

