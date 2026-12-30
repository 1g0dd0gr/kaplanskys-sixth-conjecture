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

public import LeanK6.Moduli.RootStacks.Atlases.Paths
public import LeanK6.Moduli.Stacks.LocalCharts.Harmonic
public import LeanK6.Moduli.Stacks.GeneralForms.Lemma

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.RootSpace
open CategoryTheory LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open Set Filter Topology
open scoped Classical unitInterval
open LeanK6.PeriodMaps.Spheres LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open Moduli Moduli.RootCurve
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5400
variable {m r : ℕ} [NeZero r] [Fact (2 ≤ m)]

open Presentations GeneralForms

def test (m r : ℕ) [NeZero r] [Fact (2 ≤ m)] : Test (atlas m r).Orb :=
  ⟨labelled m r,stack r Fact.out,realize m r⟩

theorem presents (m r : ℕ) [NeZero r] [Fact (2 ≤ m)] : Presents (test m r) where
  full := inferInstanceAs (realize m r).Full
  faithful := inferInstanceAs (realize m r).Faithful
  reach := reached
  basic := by
    intro p q u
    constructor
    · rintro ⟨f,h⟩
      exact finish_jump u f h
    intro h
    refine ⟨Room.exchange (x:=Room.home (m:=m) (r:=r) p.lift) (y:=Room.home q.lift) ⟨u,h⟩,?_⟩
    exact realize_jump u h

theorem presents_roots (m r : ℕ) [NeZero r] [Fact (2 ≤ m)] : Presents (roots (r:=r) (Fact.out : 2 ≤ m)) where
  full := inferInstanceAs (rootModel (r:=r) (Fact.out : 2 ≤ m)).Full
  faithful := inferInstanceAs (rootModel (r:=r) (Fact.out : 2 ≤ m)).Faithful
  reach x := by
    obtain ⟨p,rfl⟩ := (rootResolution (r:=r) (Fact.out : 2 ≤ m)).onto x
    exact ⟨p,⟨𝟙 _⟩⟩
  basic := by
    intro p q u
    constructor
    · rintro ⟨f,h⟩
      let x : Labelled m r := p.lift
      let y : Labelled m r := q.lift
      have k := (root_jump_lift (Fact.out : 2 ≤ m) x y f.val f.property).2
      change (rootModel (Fact.out : 2 ≤ m)).map (modelEdge x y u) = rootJump f.val f.property at h
      rw [← h,root_model_map] at k
      exact k
    · intro h
      exact ⟨⟨turns m r u,(rotate_turns u q.lift).trans (congrArg Bundle.TotalSpace.proj h)⟩,
        root_model_jump (Fact.out : 2 ≤ m) u h⟩

def canonical (m r : ℕ) [NeZero r] [Fact (2 ≤ m)] : Representatives (atlas m r).Orb :=
  (presents m r).canonical

variable (E : LocalSystem (atlas m r).Orb) (ss : E.Semisimple) (c : E.H)

theorem tested : Tested (Presents.tests (test m r)) E ((canonical m r).lift E ss c) :=
  (presents m r).harmonic E ss c

theorem canonical_jump {x y : RootCurve m r} (g : x ⟶ y) :
    ((canonical m r).lift E ss c).val _ _ (jump g) = 0 := (tested E ss c).1 g

theorem canonical_admissible (m r : ℕ) [NeZero r] [Fact (2 ≤ m)] :
    (labelCanonical (r:=r) (Fact.out : 2 ≤ m)).Admissible (canonical m r) (realize m r) :=
  (presents m r).admissible

theorem standard_period (p q : Labelled m r) (g : Twisted m r) :
    ((canonical m r).lift E ss c).val _ _ ((realize m r).map (modelEdge p q g)) =
      Point.integral theory (stack r (Fact.out : 2 ≤ m)) (E.pull (realize m r)) (E.pullH (realize m r) c)
        (modelEdge p q g) := (presents m r).period E ss c _

theorem square_period {X : Type} [Groupoid.{0} X] (E : LocalSystem X) (b : E.Z)
    {x y s t : X} {p : x ⟶ y} {q : s ⟶ t} {f : s ⟶ x} {g : t ⟶ y}
    (h : q ≫ g = f ≫ p) (k : b.val s x f = 0) (l : b.val t y g = 0) :
    b.val x y p = E.parallel f (b.val s t q) := by
  have c := congrArg (b.val _ _) h
  rw [b.property,b.property,k,l,map_zero,add_zero,zero_add] at c
  rw [c,E.parallel_T]

theorem shift_zero (x : Room m r) : ((canonical m r).lift E ss c).val _ _ (shift x) = 0 := by
  obtain ⟨a,h⟩ := shift_jump x
  exact (congrArg (((canonical m r).lift E ss c).val _ _) h).trans (canonical_jump E ss c a)

theorem period (x y : Room m r) (u : point x.base ⟶ point y.base) :
    ((canonical m r).lift E ss c).val _ _ u =
      E.parallel (x:=(realize m r).obj (modelPoint x.label)) (shift x)
        (Point.integral theory (stack r (Fact.out : 2 ≤ m))
        (E.pull (realize m r)) (E.pullH (realize m r) c)
        (modelEdge x.label y.label (pathEquiv x y u))) := by
  exact (square_period E ((canonical m r).lift E ss c) (all_paths x y u) (shift_zero E ss c x)
    (shift_zero E ss c y)).trans
    (congrArg (E.parallel (x:=(realize m r).obj (modelPoint x.label)) (shift x)) (standard_period E ss c x.label y.label (pathEquiv x y u)))

theorem family_period {x y : Room m r} (p : Path x y) :
    ((canonical m r).lift E ss c).val _ _ (arc p) =
      E.parallel (x:=(realize m r).obj (modelPoint x.label)) (shift x)
        (Point.integral theory (stack r (Fact.out : 2 ≤ m))
        (E.pull (realize m r)) (E.pullH (realize m r) c)
        (modelEdge x.label y.label 1)) := by
  exact (period E ss c x y (arc p)).trans (congrArg (fun g =>
    E.parallel (x:=(realize m r).obj (modelPoint x.label)) (shift x)
        (Point.integral theory (stack r (Fact.out : 2 ≤ m)) (E.pull (realize m r))
          (E.pullH (realize m r) c) (modelEdge x.label y.label g))) (path_arc p))

end LeanK6.Divisibility.RootSpace
end

