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
public import LeanK6.LinkInvariants.ClosedBraids.Diagram
public import LeanK6.LinkInvariants.ClosedBraids.Signs

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.SpatialBraid

open LeanK6.ColoredSpheres.Braid LeanK6.PeriodMaps.Sphere.Geo

variable {m : ℕ}

open LeanK6.Divisibility.Braiding LeanK6.Statements.Links
open LeanK6.Divisibility.LinkApprox LeanK6.PeriodMaps.Atlas Function Set Topology
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C : Type} {p : List C}

abbrev Pieces (u : Script p p) := Component (endsAt (code u))

def geometric (S : Stereo) (u : Script p p) : SphereLink (Pieces u) :=
  sphere S (smooth_scan (code u))

def framing (S : Stereo) (u : Script p p) : SphereFraming (geometric S u) :=
  sphereBoard S (smooth_scan (code u))

def locus (S : Stereo) (u : Script p p) : Set (S3 × C) :=
  labeledImage (parameter (geometric S u)) (paint u)

def loopClass (u : Script p p) : LoopGroup p :=
  PathClasses.loop (painted p (scan (code u)) (code_colored u))

theorem locus_eq (S : Stereo) (u : Script p p) :
    locus S u = imageOf S u := by
  rw [locus, geometric, parameter_sphere]
  rfl

theorem geometric_colored (S : Stereo) (u : Script p p) :
    ColoredSections S (locus S u) p (scan (code u)) := by
  rw [locus_eq]
  exact coloredSections _ _ _ _

theorem geometric_label_iff (S : Stereo) (u : Script p p) (c : Pieces u) (t : I) (z : ℂ) :
    (∃ s : Turn, parameter (geometric S u) (c, s) = S.toSphere (tube ((t.val : Turn), z))) ↔
      ∃ i, component (endsAt (code u)) i = c ∧ (scan (code u) t).val i = z := by
  rw [geometric, parameter_sphere, ← component_section]
  exact exists_congr fun _ => S.injective_toSphere.eq_iff

theorem geometric_read (S : Stereo) (u : Script p p) (t : Tangle C .empty .empty) :
    ReadsTangle S (locus S u) t ↔ Isotopic t (Braiding.closed u.draw) := by
  rw [locus_eq]
  exact reads_closed_iff _ _ _

theorem geometric_link (S : Stereo) (u : Script p p) (L : FramedLink C) :
    ReadsLink S (locus S u) L ↔ L = Closure.close u.draw := by
  rw [locus_eq]
  exact reads_link_iff _ _ _

theorem geometric_events (S : Stereo) (u : Script p p) {g : Perm p.length} {b : Travel g}
    {es : List (Event p.length)} (hb : Sections S (shadow (locus S u)) b)
    (he : Transcript b es) :
    g = endsAt (code u) ∧ es = events (code u) ∧ es.map Event.letter = code u := by
  rw [locus_eq, imageOf, shadow_image] at hb
  exact sphere_reading _ _ hb he

theorem geometric_loop (S : Stereo) (u : Script p p) {g : Perm p.length} {b : Travel g}
    (h : g ∈ young p.get) (hb : Sections S (shadow (locus S u)) b) :
    PathClasses.loop (painted p b h) = loopClass u := by
  apply congrArg PathClasses.loop
  apply Path.ext
  funext t
  have e := congrFun (hb.determined (geometric_colored S u).sections) t
  exact congrArg (project (young p.get)) e

theorem geometric_artin (u : Script p p) : artin p (loopClass u) = u.braid :=
  scan_colored u

theorem geometric_recovers (S : Stereo) (u : Script p p) {g : Perm p.length} {b : Travel g}
    (h : g ∈ young p.get) (hb : Sections S (shadow (locus S u)) b) :
    artin p (PathClasses.loop (painted p b h)) = u.braid := by
  rw [geometric_loop S u h hb, geometric_artin]

structure Realizes (S : Stereo) (u : Script p p) (L : FramedLink C) : Prop where
  positive : S.Positive
  spatial : BlackboardBraid S (geometric S u) (framing S u)
  sections : ColoredSections S (locus S u) p (scan (code u))
  events : Transcript (scan (code u)) (events (code u))
  artinClass : artin p (loopClass u) = u.braid
  reads : ReadsLink S (locus S u) L

theorem realizes_closed (S : Stereo) (hS : S.Positive) (u : Script p p) :
    Realizes S u (Closure.close u.draw) :=
  ⟨hS, blackboard_braid _ _, geometric_colored _ _, transcript _, geometric_artin _,
    (geometric_link S u _).mpr rfl⟩

namespace Realizes

variable {S : Stereo} {u : Script p p} {L : FramedLink C}

theorem closure (h : Realizes S u L) : L = Closure.close u.draw :=
  (geometric_link S u L).mp h.reads

theorem unique (h : Realizes S u L) {M : FramedLink C} (hM : ReadsLink S (locus S u) M) :
    M = L := hM.unique h.reads

theorem recover (h : Realizes S u L) {v : List (Letter p.length)}
    (hv : Spells S (shadow (locus S u)) v) : v = code u :=
  hv.unique ⟨_, _, _, h.sections.sections, h.events, events_letters _⟩

theorem all_crossings (h : Realizes S u L) {x y : E3} :
    DoublePoint (scan (code u)) x y ↔
      ∃ e ∈ SpatialBraid.events (code u), AtEvent (scan (code u)) x y e :=
  h.events.double_iff _ _

theorem signed (h : Realizes S u L) (e : Event p.length)
    (he : e ∈ SpatialBraid.events (code u)) :
    (0 < crossingDet (scan (code u)) e ↔ e.letter.over = true) ∧
    (crossingDet (scan (code u)) e < 0 ↔ e.letter.over = false) :=
  (h.events.checked _ he).sign_geometry (smooth_scan _)

end Realizes

theorem tangle_in_chart (S : Stereo) (hS : S.Positive) (t : Tangle C .empty .empty) :
    ∃ (p : List C) (u : Script p p), NoBends u.draw ∧
      Isotopic t (Braiding.closed u.draw) ∧ ReadsTangle S (locus S u) t ∧
      Realizes S u (Quot.mk Isotopic t) := by
  obtain ⟨p, u, h, ht⟩ := alexander t
  refine ⟨p, u, h, ht, (geometric_read _ _ _).mpr ht, ?_⟩
  have e : (Quot.mk Isotopic t : FramedLink C) = Closure.close u.draw := Quot.sound ht
  rw [e]
  exact realizes_closed S hS u

theorem link_in_chart (S : Stereo) (hS : S.Positive) (L : FramedLink C) :
    ∃ (p : List C) (u : Script p p), NoBends u.draw ∧ L = Closure.close u.draw ∧
      Realizes S u L := by
  obtain ⟨p, u, h, he⟩ := braid_closure L
  exact ⟨p, u, h, he, he.symm ▸ realizes_closed S hS u⟩

theorem alexander_spatial (t : Tangle C .empty .empty) :
    ∃ (S : Stereo) (p : List C) (u : Script p p), NoBends u.draw ∧
      Isotopic t (Braiding.closed u.draw) ∧ ReadsTangle S (locus S u) t ∧
      Realizes S u (Quot.mk Isotopic t) := by
  obtain ⟨S, hS⟩ := positive_chart
  exact ⟨S, tangle_in_chart S hS t⟩

theorem braid_closure_spatial (L : FramedLink C) :
    ∃ (S : Stereo) (p : List C) (u : Script p p), NoBends u.draw ∧
      L = Closure.close u.draw ∧ Realizes S u L := by
  obtain ⟨S, hS⟩ := positive_chart
  exact ⟨S, link_in_chart S hS L⟩

end LeanK6.Divisibility.SpatialBraid
end

