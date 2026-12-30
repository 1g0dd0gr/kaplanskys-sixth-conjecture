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

public import LeanK6.Moduli.RootStacks.Equations.SewPathStage

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 147000
set_option maxRecDepth 4800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7000

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset
namespace Sew
variable {m t s n a r : ℕ}
variable {C C' : Tree t} {D D' : Tree s} {G : Tree n} {J : Join t s n a}
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

open CategoryTheory Orbifold
open scoped CategoryTheory.Prod
open RootSpace
open Moduli.RootCurve

variable [NeZero r]
 
open Filter Topology
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
variable [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
local notation "ht" => (Fact.out : 2 ≤ t)
local notation "hs" => (Fact.out : 2 ≤ s)
local notation "hn" => (Fact.out : 2 ≤ n)

variable (J : Join t s n a)
variable {x x' : Room t r} {y y' : Room s r}


omit [NeZero r] [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)] in
theorem motion_mul (f g : Twisted t r) (u v : Twisted s r) :
    joinMotion J (f*g) (u*v) = joinMotion J f u * joinMotion J g v :=
  map_mul (clutchHom r J.sum J.mark J.one) (f,u) (g,v)

omit [NeZero r] [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)] in
theorem motion_one : joinMotion J (1 : Twisted t r) 1 = 1 :=
  map_one (clutchHom r J.sum J.mark J.one)

theorem horizontal_image (b : Room s r) (x y : Room t r)
    (p : point x.base ⟶ point y.base) :
    pathEquiv (room J x b) (room J y b)
      (carryH J b x y p) = joinMotion J (pathEquiv x y p) 1 := by
  refine room_paths (m:=t) (r:=r) (fun x y p => pathEquiv (room J x b) (room J y b)
    (carryH J b x y p) = joinMotion J (pathEquiv x y p) 1) ?_ ?_ ?_ x y p
  · intro x y a
    rw [path_mark]
    unfold carryH RootSpace.jump
    rw [carry_jump]
    have e := transfer J (a) (Room.one b)
    rw [one_transfer] at e
    change pathEquiv (room J x b) (room J y b) (RootSpace.jump (arrow J (Room.transfer a) (𝟙 b.base))) = _
    rw [e,path_mark]
    rfl
  · intro x y p
    rw [path_arc,motion_one]
    unfold carryH GroupoidEquivalence.Bridge.arc
    rw [carry_arc ((family J r).left b.base) (p.map (bridge t r).base.continuous)]
    exact path_arc (m:=n) (r:=r) (p.map ((room_continuous J).comp (continuous_id.prodMk (continuous_const (y:=b)))))
  · intro x y z p q h k
    unfold carryH at *
    rw [carry_comp,path_comp _ (room J y b),h,k,← motion_mul,path_comp x y z,one_mul]

theorem vertical_image (b : Room t r) (x y : Room s r)
    (p : point x.base ⟶ point y.base) :
    pathEquiv (room J b x) (room J b y)
      (carryV J b x y p) = joinMotion J 1 (pathEquiv x y p) := by
  refine room_paths (m:=s) (r:=r) (fun x y p => pathEquiv (room J b x) (room J b y)
    (carryV J b x y p) = joinMotion J 1 (pathEquiv x y p)) ?_ ?_ ?_ x y p
  · intro x y a
    rw [path_mark]
    unfold carryV RootSpace.jump
    rw [carry_jump]
    have e := transfer J (Room.one b) (a)
    rw [one_transfer] at e
    change pathEquiv (room J b x) (room J b y) (RootSpace.jump (arrow J (𝟙 b.base) (Room.transfer a))) = _
    rw [e,path_mark]
    rfl
  · intro x y p
    rw [path_arc,motion_one]
    unfold carryV GroupoidEquivalence.Bridge.arc
    rw [carry_arc ((family J r).right b.base) (p.map (bridge s r).base.continuous)]
    exact path_arc (m:=n) (r:=r) (p.map ((room_continuous J).comp ((continuous_const (y:=b)).prodMk continuous_id)))
  · intro x y z p q h k
    unfold carryV at *
    rw [carry_comp,path_comp _ (room J b y),h,k,← motion_mul,path_comp x y z,one_mul]

theorem path_image (x x' : Room t r) (y y' : Room s r)
    (f : point x.base ⟶ point x'.base) (g : point y.base ⟶ point y'.base) :
    pathEquiv (room J x y) (room J x' y') (carryPair J x x' y y' f g) =
      joinMotion J (pathEquiv x x' f) (pathEquiv y y' g) := by
  unfold carryPair
  rw [path_comp _ (room J x' y),horizontal_image,vertical_image,← motion_mul,one_mul,mul_one]

end Sew

end LeanK6.Divisibility.RootAlgebra
end
