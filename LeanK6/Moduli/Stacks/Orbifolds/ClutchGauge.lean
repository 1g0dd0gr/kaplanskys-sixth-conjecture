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

public import LeanK6.Moduli.Stacks.Orbifolds.RootedComposition
public import LeanK6.Moduli.MarkedSpheres.Gluing
public import LeanK6.Moduli.Stacks.Orbifolds.ClutchAction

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
open scoped CategoryTheory.Prod Classical

variable {m r t s n a : ℕ} [NeZero r] (J : Join t s n a)

def graftPhase (g : Gauge t r) (h : Gauge s r) (i j : Fin n) : Phase r :=
  if i ∈ run n a s ∧ j ∈ run n a s then
    if i = j then g.val ⟨a,J.mark⟩ ⟨a,J.mark⟩ * h.val (J.into i) (J.into i)
    else (g.val ⟨a,J.mark⟩ ⟨a,J.mark⟩)⁻¹ * h.val (J.into i) (J.into j)
  else g.val (J.out i) (J.out j)

theorem graft_phase (g : Twisted t r) (h : Twisted s r) (i j : Fin n) :
    graftPhase J (turns t r g) (turns s r h) i j = phase r i j (joinMotion J g h) := by
  unfold graftPhase
  split
  · rename_i a
    split
    · subst j
      exact (inside_frame J a.1 g h).symm
    · rename_i ne
      exact (inside_edge J ne a.1 a.2 g h).symm
  · rename_i a
    exact (outside_edge J a g h).symm

def graftGauge (g : Gauge t r) (h : Gauge s r) : Gauge n r :=
  ⟨graftPhase J g h,by
    obtain ⟨g,rfl⟩ := turns_onto g
    obtain ⟨h,rfl⟩ := turns_onto h
    intro i j
    rw [graft_phase,graft_phase]
    exact (turns n r (joinMotion J g h)).property i j⟩

theorem graft_turns (g : Twisted t r) (h : Twisted s r) :
    graftGauge J (turns t r g) (turns s r h) = turns n r (joinMotion J g h) :=
  Subtype.ext (funext fun i => funext fun j => graft_phase J g h i j)

def gaugeClutch (r : ℕ) [NeZero r] : Gauge t r × Gauge s r →* Gauge n r where
  toFun u := graftGauge J u.1 u.2
  map_one' := by
    change graftGauge J (1 : Gauge t r) 1 = 1
    rw [← map_one (turns t r),← map_one (turns s r),graft_turns]
    exact map_one ((turns n r).comp (clutchHom r J.sum J.mark J.one))
  map_mul' := by
    rintro ⟨g,h⟩ ⟨k,l⟩
    obtain ⟨g,rfl⟩ := turns_onto g
    obtain ⟨h,rfl⟩ := turns_onto h
    obtain ⟨k,rfl⟩ := turns_onto k
    obtain ⟨l,rfl⟩ := turns_onto l
    dsimp only [Prod.fst_mul,Prod.snd_mul]
    rw [← map_mul,← map_mul,graft_turns,graft_turns,graft_turns]
    exact map_mul ((turns n r).comp (clutchHom r J.sum J.mark J.one)) (g,h) (k,l)

theorem gauge_clutch_turns (g : Twisted t r) (h : Twisted s r) :
    gaugeClutch J r (turns t r g,turns s r h) =
      turns n r (clutchHom r J.sum J.mark J.one (g,h)) := graft_turns J g h

theorem graft_action (g : Gauge t r) (h : Gauge s r) (x : Stable t r) (y : Stable s r) :
    J.graft (rotate g x) (rotate h y) = rotate (gaugeClutch J r (g,h)) (J.graft x y) := by
  obtain ⟨g,rfl⟩ := turns_onto g
  obtain ⟨h,rfl⟩ := turns_onto h
  obtain ⟨p,rfl⟩ := labelled_surj x
  obtain ⟨q,rfl⟩ := labelled_surj y
  rw [rotate_turns,rotate_turns,← J.glue_proj,J.glue_act,gauge_clutch_turns,← J.glue_proj,
    rotate_turns]

def labelledClutch (r : ℕ) [NeZero r] :
    Cover.Map ((labelled t r).prod (labelled s r)) (labelled n r) where
  hom := clutchHom r J.sum J.mark J.one
  map u := J.glue u.1 u.2
  equiv g x := J.glue_act g.1 g.2 x.1 x.2

def rootedClutch (r : ℕ) [NeZero r] :
    Cover.Map ((rooted t r).prod (rooted s r)) (rooted n r) where
  hom := gaugeClutch J r
  map u := J.graft u.1 u.2
  equiv g x := graft_action J g.1 g.2 x.1 x.2

def sphereClutch (r : ℕ) [NeZero r] : Atlas.Family (sphereAtlas t r) (sphereAtlas s r) (sphereAtlas n r) :=
  Action.continuousFamily (A := labelled t r) (D := labelled s r) (B := labelled n r)
    (labelledClutch J r) J.glue_continuous

def rootClutch (r : ℕ) [NeZero r] : Atlas.Family (rootAtlas t r) (rootAtlas s r) (rootAtlas n r) :=
  Action.continuousFamily (rootedClutch J r) J.graft_continuous

theorem sphere_clutch_object (p : Labelled t r) (q : Labelled s r) :
    (sphereClutch J r).induced.obj (spherePoint p,spherePoint q) = spherePoint (J.glue p q) := rfl

theorem root_clutch_object (x : Stable t r) (y : Stable s r) :
    (rootClutch J r).induced.obj (rootPoint x,rootPoint y) = rootPoint (J.graft x y) := rfl

theorem sphere_clutch_paths (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n)
    {p p' : Labelled t r} {q q' : Labelled s r} (u : spherePoint p ⟶ spherePoint p')
    (v : spherePoint q ⟶ spherePoint q') :
    sphere_paths hn (J.glue p q) (J.glue p' q') ((sphereClutch J r).induced.map (u ×ₘ v)) =
      clutchHom r J.sum J.mark J.one (sphere_paths ht p p' u,sphere_paths hs q q' v) :=
  Action.label_family (labelledClutch J r) J.glue_continuous u v

theorem root_clutch_labels {x x' : Stable t r} {y y' : Stable s r}
    (u : rootPoint x ⟶ rootPoint x') (v : rootPoint y ⟶ rootPoint y') :
    Point.label ((Action.labels (rooted n r)).map ((rootClutch J r).induced.map (u ×ₘ v))) =
      gaugeClutch J r (Point.label ((Action.labels (rooted t r)).map u),
        Point.label ((Action.labels (rooted s r)).map v)) :=
  Action.label_family (rootedClutch J r) J.graft_continuous u v

end LeanK6.Divisibility.Orbifold
end
