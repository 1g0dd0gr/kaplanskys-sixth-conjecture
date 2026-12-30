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

public import LeanK6.Moduli.RootStacks.Atlases.Pull
public import LeanK6.Moduli.Stacks.Uniformization.HolomorphicFamily

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.Divisibility.Orbifold

namespace LeanK6.Divisibility.RootForms
open Cochain Canonical Moduli Elliptic Topology Filter BoundaryRigidity
open scoped Classical RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal
open LeanK6.PeriodMaps.Sphere.Geo.Latitude

variable {m n r : ℕ} [NeZero r] {hm : 2 ≤ m} {hn : 2 ≤ n}

namespace Slice
variable {f : Twisted m r →* Twisted n r} (F : Slice hm hn f)

open NormalAction Moduli.RootCurve

def rootGeometry (r : ℕ) [NeZero r] {m : ℕ} (h : 2 ≤ m) :
    Uniformization.Model (rootAtlas m r).Orb := by
  letI : Fact (2 ≤ m) := ⟨h⟩
  let H := (RootSpace.rootsDisplay m r).toAtlas
  have : H.IsEquivalence := inferInstanceAs
    ((sphere_presentation (r:=r) h).trans (rootModelEquivalence (r:=r) h)).functor.IsEquivalence
  exact {
    I := Unit
    chart _ := sphereAtlas m r
    normal _ := sphereNormal r h
    proj _ := H
    full _ := inferInstanceAs H.Full
    covers x := ⟨(),H.objPreimage x,⟨(H.objObjPreimageIso x).hom⟩⟩ }

def chartLift (i : Unit) :
    (rootGeometry r hm).Lift (rootGeometry r hn) F.base i := by
  letI : Fact (2 ≤ m) := ⟨hm⟩
  letI : Fact (2 ≤ n) := ⟨hn⟩
  let α := (RootSpace.rootsDisplay m r).overChart (RootSpace.rootsDisplay n r) F.chart F.hol
    (F:=F.base) F.iso.hom
  exact {
    target := ()
    map := (Manifold.morphism (X:=labelledSpace r hm) (Y:=labelledSpace r hn) F.chart F.hol).induced
    analytic := (Manifold.hol (X:=labelledSpace r hm) (Y:=labelledSpace r hn) F.chart F.hol).analytic
    square := (NatIso.ofComponents (fun x => asIso (α.app x)) (fun p => α.naturality p)).inv }

theorem chartLift_square (i : Unit) (p : Labelled m r) :
    (F.chartLift i).square.app (spherePoint p) = inv (F.compare p) := rfl

def geometric : (rootGeometry r hm).Slice (rootGeometry r hn) F.base := F.chartLift

variable (E : LocalSystem (rootAtlas n r).Orb) (s : E.Semisimple) (b : E.H)

theorem pull_source (p : Labelled m r) (v : (stack r hm).K.E) :
    (F.geometric.pull E s b ()).val (spherePoint p) v =
      atLift hm (E.pull F.base) (E.pullH F.base b) p v := by
  let : Fact (2 ≤ m) := ⟨hm⟩
  rw [Uniformization.Model.Slice.canonical]
  exact DFunLike.congr_fun (RootSpace.roots_omega (E.pull F.base) (F.geometric.semisimple E s)
    (E.pullH F.base b) p) v

theorem pull_target (p : Labelled m r) (v : (stack r hm).K.E) :
    (F.geometric.pull E s b ()).val (spherePoint p) v =
      E.parallel (inv (F.compare p)) (atLift hn E b (F.lift p) (F.direction p v)) := by
  let : Fact (2 ≤ n) := ⟨hn⟩
  let H := Manifold.hol (X:=labelledSpace r hm) (Y:=labelledSpace r hn) F.chart F.hol
  have t := F.geometric.evaluate E s b () (spherePoint p) (H.branch (spherePoint p)) v
  refine t.trans (congrArg (E.parallel (inv (F.compare p))) ?_)
  have td : (H.tangentMap (spherePoint p)).restrictScalars ℝ = F.direction p :=
    Manifold.tangent (X:=labelledSpace r hm) (Y:=labelledSpace r hn) F.chart F.hol (spherePoint p)
  let N := E.pull (RootSpace.rootsDisplay n r).toAtlas
  refine (N.id (spherePoint (F.lift p)) _).trans ?_
  exact (DFunLike.congr_fun (RootSpace.roots_omega E s b (F.lift p))
     (((H.tangentMap (spherePoint p)).restrictScalars ℝ) v)).trans
     (congrArg (atLift hn E b (F.lift p)) (DFunLike.congr_fun td v))

end Slice
end LeanK6.Divisibility.RootForms
end
