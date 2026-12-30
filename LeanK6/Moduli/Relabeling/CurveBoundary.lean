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

public import LeanK6.Moduli.Relabeling.CurveArrows

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.LabelAction
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open LeanK6.Divisibility Algebraic RootComparison.Etale RootComparison.Etale.Clutching
open scoped Classical

open Moduli SiteCover
open LeanK6.PeriodMaps.Spheres
variable {m r : ℕ}

open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Sphere.Geo Orbifold

open LeanK6.PeriodMaps.Canonical LeanK6.PeriodMaps.Harmonic
open Moduli.Grafted Moduli.Partitions

variable [Fact (2 ≤ m)] [NeZero r]
local notation "O" => complexPoint
local notation "hm" => (Fact.out : 2 ≤ m)

namespace Charts
variable {n : ℕ} (e : m + 1 = n) (d : Partition n)
local instance bigObject : Fact (2 ≤ big e d) := ⟨big_two e d⟩
local instance smallObject : Fact (2 ≤ small e d) := ⟨small_two e d⟩
local notation "J" => boundaryJoin e d
local notation "D" => Moduli.Partitions.cut e d

def boundaryChart (r : ℕ) [NeZero r] :
    Domain e d r ≌ Gerbe.BoundaryPoint J r :=
  (Gerbe.fromChart J r).asEquivalence

def viaChart (r : ℕ) [NeZero r] :
    Gerbe.BoundaryPoint J r ⥤ RootCurve m r :=
  (boundaryChart e d r).inverse ⋙ topological e d r

def viaRoots (r : ℕ) [NeZero r] :
    Gerbe.BoundaryPoint J r ⥤ RootCurve m r :=
  NormalizedBoundary.Branch.inclusion (Sew.Band.seamCut J) r O ⋙
    NormalizedBoundary.over m r O ⋙ onPoints e d r

open CategoryTheory.Functor

def boundaryComparison (r : ℕ) [NeZero r] : viaChart e d r ≅ viaRoots e d r :=
  isoWhiskerLeft (boundaryChart e d r).inverse (natural e d r) ≪≫
    (associator (boundaryChart e d r).inverse (boundaryChart e d r).functor
      (viaRoots e d r)).symm ≪≫
    isoWhiskerRight (boundaryChart e d r).counitIso (viaRoots e d r) ≪≫
    (viaRoots e d r).leftUnitor

theorem boundary_square {X Y : Gerbe.BoundaryPoint J r} (u : X ⟶ Y) :
    (viaChart e d r).map u ≫ (boundaryComparison e d r).hom.app Y =
    (boundaryComparison e d r).hom.app X ≫ (viaRoots e d r).map u :=
  (boundaryComparison e d r).hom.naturality u

theorem boundary_inertia {X : Gerbe.BoundaryPoint J r} (u : X ⟶ X)
    (b : (viaChart e d r).obj X ⟶ (viaRoots e d r).obj X) :
    (viaChart e d r).map u ≫ b = b ≫ (viaRoots e d r).map u :=
  commutes_of_scale (conjugate_scale (boundary_square e d u)) b

end Charts

end LeanK6.Divisibility.RootAlgebra.LabelAction
end

