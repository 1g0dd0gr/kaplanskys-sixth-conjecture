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

public import LeanK6.Moduli.RootStacks.BoundaryDivisors.Points
public import LeanK6.Moduli.RootStacks.BoundaryGerbes.GerbeQuotient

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

abbrev chartN (x : Pair t s r) : Action.Chart (normalized J ht hs r) := ⟨x⟩

abbrev chartD (x : Pair t s r) : Action.Chart (component J r) := ⟨clutchPoint J hs x⟩

def classifyEquiv (x y : Pair t s r) :
    (output J x ⟶ output J y) ≃ (chartN J x ⟶ chartN J y) :=
  Equiv.ofBijective (fun u => ⟨classify J u,classify_mem J u⟩) (by
    constructor
    · intro u v e
      exact classify_injective J x y (congrArg Subtype.val e)
    · intro g
      obtain ⟨u,h⟩ := classify_onto J x y g.val g.property
      exact ⟨u,Subtype.ext h⟩)

def fromChart (r : ℕ) [NeZero r] :
    Action.Chart (normalized J ht hs r) ⥤ BoundaryPoint J r where
  obj x := marked J x.val
  map {x y} a := (classifyEquiv J x.val y.val).symm a
  map_id x := by
    apply (classifyEquiv J x.val x.val).injective
    exact ((classifyEquiv J x.val x.val).apply_symm_apply _).trans
      (Subtype.ext (classify_id J x.val).symm)
  map_comp {x y z} p q := by
    apply (classifyEquiv J x.val z.val).injective
    rw [Equiv.apply_symm_apply]
    have e := congrArg Subtype.val ((classifyEquiv J x.val y.val).apply_symm_apply p)
    have f := congrArg Subtype.val ((classifyEquiv J y.val z.val).apply_symm_apply q)
    exact Subtype.ext ((classify_comp J _ _).trans (congrArg₂ (· * ·) e f)).symm

def classifyFull : (fromChart J r).FullyFaithful where
  preimage {x y} u := classifyEquiv J x.val y.val u
  map_preimage {x y} u := (classifyEquiv J x.val y.val).symm_apply_apply u
  preimage_map {x y} u := (classifyEquiv J x.val y.val).apply_symm_apply u

instance chart_equivalence : (fromChart J r).IsEquivalence where
  faithful := (classifyFull J).faithful
  full := (classifyFull J).full
  essSurj := ⟨fun z => by
    obtain ⟨x,⟨a⟩⟩ := marked_onto J z
    exact ⟨chartN J x,⟨asIso a⟩⟩⟩

section Transport
universe u v
variable {B : Type u} [Category.{v} B] (L : BoundaryPoint J r ≌ B)

def transportBoundary :
    Action.Chart (normalized J ht hs r) ≌ B :=
  (fromChart J r).asEquivalence.trans L

def arrowMap {x y : Pair t s r} (u : output J x ⟶ output J y) :
    L.functor.obj (marked J x) ⟶ L.functor.obj (marked J y) :=
  L.functor.map (X := marked J x) (Y := marked J y) u

def arrowEquiv (x y : Pair t s r) :
    (L.functor.obj (marked J x) ⟶ L.functor.obj (marked J y)) ≃ (chartN J x ⟶ chartN J y) :=
  ((transportBoundary J L).fullyFaithfulFunctor.homEquiv
    (X := chartN J x) (Y := chartN J y)).symm

theorem arrowEquiv_apply (u : output J x ⟶ output J y) :
    (arrowEquiv J L x y (arrowMap J L u)).val = classify J u := by
  have h := congrArg (fun v : output J x ⟶ output J y => arrowMap J L v)
    ((classifyEquiv J x y).symm_apply_apply u)
  have e : arrowEquiv J L x y (arrowMap J L u) = classifyEquiv J x y u :=
    (arrowEquiv J L x y).eq_symm_apply.mp h.symm
  exact congrArg Subtype.val e
end Transport

def boundaryEquivalence (r : ℕ) [NeZero r] :
    Action.Chart (normalized J ht hs r) ≌ LineBoundary J r O :=
  transportBoundary J (lineComparison J r O)

abbrev intrinsic (x : Pair t s r) := (toLines J r O).obj (marked J x)

def lineArrow {x y : Pair t s r} (u : output J x ⟶ output J y) :
    intrinsic J x ⟶ intrinsic J y := arrowMap J (lineComparison J r O) u

def normalizedArrow (x y : Pair t s r) :
    (intrinsic J x ⟶ intrinsic J y) ≃ (chartN J x ⟶ chartN J y) :=
  ((boundaryEquivalence J r).fullyFaithfulFunctor.homEquiv
    (X := chartN J x) (Y := chartN J y)).symm

theorem normalizedArrow_apply (u : output J x ⟶ output J y) :
    (normalizedArrow J x y (lineArrow J u)).val = classify J u :=
  arrowEquiv_apply J (lineComparison J r O) u

end Gerbe

end LeanK6.Divisibility.RootComparison.Etale
end
