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

public import LeanK6.Moduli.RootStacks.Rotations.TurnContinuity

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Sew.Turning
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset Topology Filter
open Refinement

variable {m r : ℕ} {T U : Tree m}
variable {R S : Type} [CommRing R] [CommRing S]
variable {M N : Type} [CommGroup M] [CommGroup N]
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open RootForms.Refinement
open CategoryTheory Orbifold RootSpace Moduli.RootCurve
open scoped CategoryTheory.Prod
local notation "h₃" => (by decide : 2 ≤ 3)
local instance : Fact (2 ≤ 3) := ⟨h₃⟩
variable {C D : Tree 3}

open LeanK6.PeriodMaps.Harmonic
variable [NeZero r]

def onArrow (x y : Room 3 r) (f : point x.base ⟶ point y.base) :
    point (room x).base ⟶ point (room y).base :=
  carry (analytic r) (a:=x.base) (b:=y.base) f

theorem path_image (x y : Room 3 r) (f : point x.base ⟶ point y.base) :
    pathEquiv (room x) (room y) (onArrow x y f) = turnFour r (pathEquiv x y f) := by
  refine room_paths (m:=3) (r:=r) (fun x y f => pathEquiv (room x) (room y)
    (onArrow x y f) = turnFour r (pathEquiv x y f)) ?_ ?_ ?_ x y f
  · intro x y a
    rw [path_mark]
    unfold onArrow RootSpace.jump
    rw [carry_jump]
    change pathEquiv (room x) (room y) (RootSpace.jump (arrow (Room.transfer a))) = _
    rw [transfer,path_mark]
    rfl
  · intro x y p
    rw [path_arc,map_one]
    unfold onArrow GroupoidEquivalence.Bridge.arc
    rw [carry_arc (analytic r) (p.map (bridge 3 r).base.continuous)]
    exact path_arc (m:=3) (r:=r) (p.map room_continuous)
  · intro x y z p q h k
    unfold onArrow at *
    rw [carry_comp,path_comp _ (room y),h,k,path_comp x y z,map_mul]

def bridgeArrow (p : Labelled 3 r) :
    point (room (Room.home p)).base ⟶ point (Room.home (turnover p)).base :=
  (bridge 3 r).connect (x:=room (Room.home p)) (y:=Room.home (turnover p)) rfl

theorem bridgeArrow_mark (p : Labelled 3 r) :
    pathEquiv (room (Room.home p)) (Room.home (turnover p)) (bridgeArrow p) = 1 :=
  (bridge 3 r).relative_cross (x:=room (Room.home p)) (y:=Room.home (turnover p))
    (g:=1) (one_smul _ _)

theorem model_natural (p q : Labelled 3 r) (g : Twisted 3 r) :
    onArrow (Room.home p) (Room.home q) ((realize 3 r).map (modelEdge p q g)) ≫
      bridgeArrow q = bridgeArrow p ≫
      (realize 3 r).map (modelEdge (turnover p) (turnover q) (turnFour r g)) := by
  apply (pathEquiv (room (Room.home p)) (Room.home (turnover q))).injective
  rw [path_comp _ (room (Room.home q)),bridgeArrow_mark,mul_one,
    path_image (Room.home p) (Room.home q) ((realize 3 r).map (modelEdge p q g)),
    path_realize p q g,path_comp _ (Room.home (turnover p)),bridgeArrow_mark,one_mul,path_realize]

def labelMove (r : ℕ) [NeZero r] :
    Cover.Map (labelled 3 r) (labelled 3 r) where
  hom := turnFour r
  map := turnover
  equiv := turnover_act

def modelComparison (r : ℕ) [NeZero r] :
    realize 3 r ⋙ (analytic r).induced ≅ Point.map (labelMove r) ⋙ realize 3 r :=
  NatIso.ofComponents (fun x => asIso (bridgeArrow x.lift))
    (fun {x y} f => model_natural x.lift y.lift f)

end LeanK6.Divisibility.RootAlgebra.Sew.Turning
end
