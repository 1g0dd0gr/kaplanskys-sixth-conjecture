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

public import LeanK6.Moduli.Stacks.Orbifolds.ClutchSlices

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps

namespace LeanK6.Divisibility.Orbifold

universe u v w z

open Harmonic Spheres Moduli
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open scoped CategoryTheory.Prod

variable {m r t s n a : ℕ} [NeZero r] (J : Join t s n a)

theorem sphere_clutch_jumps {p p' : Labelled t r} {q q' : Labelled s r}
    (g : Twisted t r) (h : Twisted s r) (eg : g • p' = p) (eh : h • q' = q) :
    (sphereClutch J r).induced.map (sphereJump g eg ×ₘ sphereJump h eh) =
      sphereJump (joinMotion J g h)
        ((J.glue_act g h p' q').symm.trans (congrArg₂ J.glue eg eh)) :=
  (sphereClutch J r).map_jumps
    (show (⟨p⟩ : Action.Chart (labelled t r)) ⟶ ⟨p'⟩ from ⟨g,eg⟩)
    (show (⟨q⟩ : Action.Chart (labelled s r)) ⟶ ⟨q'⟩ from ⟨h,eh⟩)

theorem root_clutch_jumps {x x' : Stable t r} {y y' : Stable s r}
    (g : Gauge t r) (h : Gauge s r) (eg : rotate g x' = x) (eh : rotate h y' = y) :
    (rootClutch J r).induced.map (rootJump g eg ×ₘ rootJump h eh) =
      rootJump (gaugeClutch J r (g,h))
        ((graft_action J g h x' y').symm.trans (congrArg₂ J.graft eg eh)) :=
  (rootClutch J r).map_jumps
    (show (⟨x⟩ : Action.Chart (rooted t r)) ⟶ ⟨x'⟩ from ⟨g,eg⟩)
    (show (⟨y⟩ : Action.Chart (rooted s r)) ⟶ ⟨y'⟩ from ⟨h,eh⟩)

theorem clutch_path_jumps {p p' : Labelled t r} {q q' : Labelled s r}
    (g : Twisted t r) (h : Twisted s r) (eg : g • p' = p) (eh : h • q' = q) :
    clutchPath J p p' q q'
      (rootJump (turns t r g) ((rotate_turns g p').trans (congrArg Bundle.TotalSpace.proj eg)))
      (rootJump (turns s r h) ((rotate_turns h q').trans (congrArg Bundle.TotalSpace.proj eh))) =
      rootJump (turns n r (joinMotion J g h)) ((rotate_turns (joinMotion J g h) (J.glue p' q')).trans
        (congrArg Bundle.TotalSpace.proj
          ((J.glue_act g h p' q').symm.trans (congrArg₂ J.glue eg eh)))) := by
  have e := clutch_path_project J (sphereJump g eg) (sphereJump h eh)
  rw [root_arrows_apply,root_arrows_apply,root_jump_project,root_jump_project,
    sphere_clutch_jumps,root_jump_project] at e
  exact e

abbrev RootAutomorphisms (x : Stable m r) := ↥(MulAction.stabilizer (Gauge m r) x)

def rootInertia (x : Stable m r) : RootAutomorphisms x →* (rootPoint x ⟶ rootPoint x) where
  toFun g := rootJump g.val (MulAction.mem_stabilizer_iff.mp g.property)
  map_one' := (rootAtlas m r).jump_id (⟨x⟩ : Action.Chart (rooted m r))
  map_mul' g h := (rootAtlas m r).jump_comp
    (show (⟨x⟩ : Action.Chart (rooted m r)) ⟶ ⟨x⟩ from
      ⟨g.val,MulAction.mem_stabilizer_iff.mp g.property⟩)
    (show (⟨x⟩ : Action.Chart (rooted m r)) ⟶ ⟨x⟩ from
      ⟨h.val,MulAction.mem_stabilizer_iff.mp h.property⟩)

theorem root_inertia_label (hm : 2 ≤ m) (p : Labelled m r) (g : RootAutomorphisms p.proj) :
    root_loops hm p (rootInertia p.proj g) = ((stabilizerEquiv p).symm g).val :=
  root_inertia hm p g

def graftInertia (x : Stable t r) (y : Stable s r) :
    RootAutomorphisms x × RootAutomorphisms y →* RootAutomorphisms (J.graft x y) where
  toFun u := ⟨gaugeClutch J r (u.1.val,u.2.val),
    (graft_action J u.1.val u.2.val x y).symm.trans (congrArg₂ J.graft
      (MulAction.mem_stabilizer_iff.mp u.1.property) (MulAction.mem_stabilizer_iff.mp u.2.property))⟩
  map_one' := Subtype.ext (map_one (gaugeClutch J r))
  map_mul' u v := Subtype.ext (map_mul (gaugeClutch J r) (u.1.val,u.2.val) (v.1.val,v.2.val))

theorem graft_inertia (x : Stable t r) (y : Stable s r)
    (g : RootAutomorphisms x) (h : RootAutomorphisms y) :
    (rootClutch J r).induced.map (rootInertia x g ×ₘ rootInertia y h) =
      rootInertia (J.graft x y) (graftInertia J x y (g,h)) :=
  root_clutch_jumps J g.val h.val (MulAction.mem_stabilizer_iff.mp g.property)
    (MulAction.mem_stabilizer_iff.mp h.property)

theorem clutch_inertia (p : Labelled t r) (q : Labelled s r)
    (g : RootAutomorphisms p.proj) (h : RootAutomorphisms q.proj) :
    clutchPath J p p q q (rootInertia p.proj g) (rootInertia q.proj h) =
      rootInertia (J.glue p q).proj (stabilizerEquiv (J.glue p q)
        (glueAutomorphisms J p q ((stabilizerEquiv p).symm g,(stabilizerEquiv q).symm h))) := by
  obtain ⟨g,rfl⟩ := (stabilizerEquiv p).surjective g
  obtain ⟨h,rfl⟩ := (stabilizerEquiv q).surjective h
  rw [MulEquiv.symm_apply_apply,MulEquiv.symm_apply_apply]
  exact clutch_path_jumps J g.val h.val (MulAction.mem_stabilizer_iff.mp g.property)
    (MulAction.mem_stabilizer_iff.mp h.property)

theorem graft_inertia_label (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n)
    (p : Labelled t r) (q : Labelled s r)
    (g : RootAutomorphisms p.proj) (h : RootAutomorphisms q.proj) :
    graftLoops J hn p q ((rootClutch J r).induced.map
      (rootInertia p.proj g ×ₘ rootInertia q.proj h)) =
      (glueAutomorphisms J p q ((stabilizerEquiv p).symm g,(stabilizerEquiv q).symm h)).val := by
  rw [graft_loops J ht hs,root_inertia_label,root_inertia_label]
  rfl

def clutchAutomorphism (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n)
    (p : Labelled t r) (q : Labelled s r)
    (g : RootAutomorphisms p.proj) (h : RootAutomorphisms q.proj) : Automorphisms (J.glue p q) :=
  ⟨graftLoops J hn p q ((rootClutch J r).induced.map
    (rootInertia p.proj g ×ₘ rootInertia q.proj h)),by
      rw [graft_inertia_label J ht hs]
      exact Subtype.property _⟩

theorem root_clutch_matches (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n)
    (p : Labelled t r) (q : Labelled s r)
    (g : RootAutomorphisms p.proj) (h : RootAutomorphisms q.proj) :
    Matches (reconstruct_graft J p q) ht hs
      (rootCharacters ht p ((stabilizerEquiv p).symm g))
      (rootCharacters hs q ((stabilizerEquiv q).symm h))
      (rootCharacters hn (J.glue p q) (clutchAutomorphism J ht hs hn p q g h)) := by
  have e : clutchAutomorphism J ht hs hn p q g h =
      glueAutomorphisms J p q ((stabilizerEquiv p).symm g,(stabilizerEquiv q).symm h) :=
    Subtype.ext (graft_inertia_label J ht hs hn p q g h)
  rw [e]
  exact labelled_glue_roots J ht hs hn _ _

end LeanK6.Divisibility.Orbifold
end
