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

public import LeanK6.Moduli.RootStacks.BoundaryGerbes.GerbeInput
public import LeanK6.Moduli.RootStacks.BoundaryGerbes.GerbeDivisor
public import LeanK6.Moduli.NormalizedBoundary.Universal

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical CategoryTheory.Prod
variable {S T U V : Site}
open Algebraic RootAlgebra Clutching
open LeanK6.PeriodMaps.Spheres
namespace Gerbe
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

open SiteCover RootSpace Orbifold Moduli Moduli.Grafted
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open LeanK6.PeriodMaps
local notation "O" => complexPoint
local notation "hm" => (Fact.out : 2 ≤ m)

variable {t s n a : ℕ} [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)] (J : Join t s n a)
local notation "ht" => (Fact.out : 2 ≤ t)
local notation "hs" => (Fact.out : 2 ≤ s)
local notation "hn" => (Fact.out : 2 ≤ n)
variable {x y : Pair t s r}
local notation "Q" => project J r O

def InBoundary (W : On n r S) : Prop :=
  NormalizedBoundary.Fixed (Sew.Band.seamCut J) W

theorem normalized_iff (W : On n r S) : InBoundary J W ↔
    ∀ {T : Site} (f : T ⟶ S) (h : W.domain f),
    Slice.Contains
      (Slice.ordinary (tree (W.obj f h).index) r (Sew.Band.seamCut J)).radical
      (RootComparison.Etale.read (W.obj f h)) := by
  constructor
  · intro p T f h
    have k := (NormalizedBoundary.fixed_affine_iff (Sew.Band.seamCut J) W).mp p f
      (NormalizedBoundary.presentationAt W f h)
    exact (Slice.branch_iff (Sew.Band.seamCut J) _).mp
      ((NormalizedBoundary.affine_branch_iff _ _).mp k)
  · intro p
    apply (NormalizedBoundary.fixed_iff _ W).mpr
    intro T f h
    exact (Slice.branch_iff (Sew.Band.seamCut J) _).mpr (p f h)

theorem inBoundary_iff (W : On n r S) : InBoundary J W ↔ OnDivisor J W := by
  rw [normalized_iff]
  constructor
  · intro p T f h
    exact (Slice.reduced_iff (Sew.Band.seamCut J) _).mp (p f h)
  · intro p T f h
    exact (Slice.reduced_iff (Sew.Band.seamCut J) _).mpr (p f h)

theorem boundary_iff (W : On n r S) :
    InBoundary J W ↔ essential J W ∈ etaleTopology S :=
  ⟨NormalizedBoundary.essential_of_fixed J,
    fun h => (inBoundary_iff J W).mpr ((essential_iff J W).mp h)⟩

theorem boundary_local (W : On n r S) (P : Sieve S) (hP : P ∈ etaleTopology S)
    (p : ∀ {T : Site} (f : T ⟶ S), P f → InBoundary J (W.restrict f)) :
    InBoundary J W :=
  (inBoundary_iff J W).mpr (from_cover J P hP fun f h =>
    (inBoundary_iff J _).mp (p f h))

theorem boundary_change {W W' : On n r S} (u : W ⟶ W') (p : InBoundary J W) :
    InBoundary J W' :=
  (inBoundary_iff J _).mpr (stable J u ((inBoundary_iff J _).mp p))

theorem boundary_image (X : On t r S) (Y : On s r S) :
    InBoundary J ((project J r S).obj (X,Y)) :=
  NormalizedBoundary.Universal.fixed_of_presented J
    ((essential_iff J _).mpr (vanishing J X Y))

theorem point_from_branches (W : On n r O) (p : InBoundary J W) :
    ∃ (X : On t r O) (Y : On s r O),
      Nonempty (NormalizedBoundary.sew J X Y ⟶ NormalizedBoundary.fixedObject p) := by
  obtain ⟨X,Y,⟨u⟩⟩ : essential J W (𝟙 O) :=
    etale_le_pointTopology _ ((boundary_iff J W).mp p) _
  obtain ⟨v,_,_⟩ := NormalizedBoundary.point_lift J p X Y u
  exact ⟨X,Y,⟨v⟩⟩

end Gerbe

end LeanK6.Divisibility.RootComparison.Etale
end
