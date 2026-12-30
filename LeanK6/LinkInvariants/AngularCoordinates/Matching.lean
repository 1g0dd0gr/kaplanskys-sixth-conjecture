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

public import LeanK6.LinkInvariants.AngularCoordinates.Perturb

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Angular
open SpatialBraid LinkLimit LinkApprox Framing LeanK6.Statements.Links
open LeanK6.ColoredSpheres.Braid LeanK6.PeriodMaps.Sphere.Geo
open Set Filter Topology Function Annulus Annulus.Leg Radial SweepRead Spatial
open scoped Classical ContDiff
variable {m n : ℕ} {g : Equiv.Perm (Fin m)} {b : Travel g} {i j : Fin m}
    {s t u r a d ε y z : ℝ} {I J C : Type*} {l : Filter I} {k : Filter J}
    {D : Type} {es : List (SpatialBraid.Event m)} {A B : Leg m}
    {f h : Component g → ℝ → E3} {c : Component g}

variable {col : Component g → D} {L : FramedLink D}

theorem matching (h : Thin b ε es) (q : Calculates (orbit (quick b) ε)
    (fun _ _ => vertical) col L) :
    ∃ k : ℕ, ∃ v : Component g → Fin (size g k) → E3, ∃ Y,
      Acceptable (orbit (quick b) ε) col L v ∧ Profile (shape v) b es Y := by
  let f := orbit (quick b) ε
  have p : ∀ c, Periodic (f c) 1 := periodic_orbit _ _
  have d : ∀ c, ContDiff ℝ 1 (f c) := fun c =>
    (smooth_orbit (smooth_quick h.smooth) ε c).of_le (by simp)
  obtain ⟨v,w⟩ := acceptable q (size_grows g)
  have r : ∀ᶠ k in atTop, ∀ c, NearbyFin (f c) (v k c) := w.mono fun _ t => t.nearby
  have eq : paths f = arc b ε := paths_quick b ε
  have t := paths_tracks p d (size_grows g) r
  have y : Rising (paths f) := by rw [eq]; exact rising_arc h
  have z : Follows atTop (fun k => shape (v k)) (paths f) :=
    ⟨y,w.mono fun k a => shape_rising y p (aligned_size g k) a.order,
      paths_tend p (fun c => (d c).continuous) (size_grows g) r⟩
  rw [eq] at z t
  have m := profile h z t (Eventually.of_forall fun k => shape_joined b (v k))
  obtain ⟨k,hk,Y,e⟩ := (w.and m).exists
  exact ⟨k,v k,Y,hk,e⟩

open Braiding
variable {p : List D}

theorem computes_closure (u : Script p p) :
    Calculates (circuit (scan (code u))) (fun _ _ => vertical) (paint u) (Closure.close u.draw) := by
  let b := scan (code u)
  have hb : Smooth b := smooth_scan _
  obtain ⟨ε,h⟩ := exists_thin hb (transcript (code u))
  obtain ⟨L,hl⟩ := (Tokens.to_blackboard hb).calculates 0 (paint u)
  simp only [linearPath_zero] at hl
  obtain ⟨k,v,Y,a,z⟩ := matching h ((compressed hb h.pos h.le _ _).mp hl)
  have w := anchors a.polygon (aligned_size _ k) z (paint_slot u)
  have e : L = Closure.close u.draw := a.value.symm.trans (reads_closure w z)
  exact e ▸ hl

theorem faithful {S : Stereo} (s : S.Positive) (u : Script p p) :
    Closure.close u.draw = StereoChange.canonical (SphericalLinks.classOf (framing S u) (paint u)) :=
  Tokens.closure_to_sphere s (computes_closure u)

end LeanK6.Divisibility.Angular
end

