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

public import LeanK6.Moduli.RootStacks.BoundaryDivisors.Boundary
public import LeanK6.Moduli.NormalizedBoundary.LineBranch
public import LeanK6.Moduli.RootStacks.BoundaryDivisors.Zero
public import LeanK6.Moduli.RootStacks.Ratios.CharacterRes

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

open RootAlgebra.Ratios

abbrev BoundaryOver (r : ℕ) [NeZero r] (S : Site) :=
  NormalizedBoundary.Branch (Sew.Band.seamCut J) r S

structure LineBoundary (r : ℕ) [NeZero r] (S : Site) where
  obj : Line.Roots n r S
  zero : Line.zeroLocus (Sew.Band.seamCut J) obj

def lineIso {X Y : Line.Roots n r S} (u : X ⟶ Y) : X ≅ Y :=
  Comma.isoMk (asIso u.left) (asIso u.right) u.w

instance line_groupoid : Groupoid (LineBoundary J r S) where
  Hom X Y := X.obj ⟶ Y.obj
  id X := 𝟙 X.obj
  comp u v := u ≫ v
  inv u := (lineIso u).inv
  id_comp u := Category.id_comp u
  comp_id u := Category.comp_id u
  assoc u v w := Category.assoc u v w
  inv_comp u := (lineIso u).inv_hom_id
  comp_inv u := (lineIso u).hom_inv_id

theorem is_zero (W : On n r S) :
    Line.zeroLocus (Sew.Band.seamCut J) ((Line.classifyAt n r S).obj W) ↔ InBoundary J W :=
  ⟨fun h => (normalized_iff J W).mpr ((Line.zeroLocus_iff _ W).mp h),
    NormalizedBoundary.zero_of_fixed⟩

def toLines (r : ℕ) [NeZero r] (S : Site) :
    BoundaryOver J r S ⥤ LineBoundary J r S where
  obj X := ⟨(Line.classifyAt n r S).obj X.obj,(is_zero J X.obj).mpr X.onBoundary⟩
  map u := (Line.classifyAt n r S).map u
  map_id X := (Line.classifyAt n r S).map_id X.obj
  map_comp u v := (Line.classifyAt n r S).map_comp u v

def linesFull : (toLines J r S).FullyFaithful := by
  let F := (NormalizedBoundary.lineComparison n r S).fullyFaithfulFunctor
  let I := NormalizedBoundary.Branch.inclusion (Sew.Band.seamCut J) r S
  let X := I.obj
  let inLine {A B : BoundaryOver J r S} (u : (toLines J r S).obj A ⟶ (toLines J r S).obj B) :
      (NormalizedBoundary.classify n r S).obj (X A) ⟶
        (NormalizedBoundary.classify n r S).obj (X B) := ⟨u,rfl⟩
  let inRoot {A B : BoundaryOver J r S} (u : A ⟶ B) : X A ⟶ X B := I.map u
  exact {
    preimage u := (F.preimage (inLine u)).map
    map_preimage u := congrArg NormalizedBoundary.LineObject.Hom.map (F.map_preimage (inLine u))
    preimage_map u := congrArg NormalizedBoundary.Object.Hom.map (F.preimage_map (inRoot u)) }

theorem linesOnto (W : LineBoundary J r S) :
    ∃ X : BoundaryOver J r S, Nonempty ((toLines J r S).obj X ⟶ W) := by
  let : (Line.classifyAt n r S).IsEquivalence := Line.classifies (.mk (op S))
  let X := (Line.classifyAt n r S).objPreimage W.obj
  let e := (Line.classifyAt n r S).objObjPreimageIso W.obj
  have h : InBoundary J X :=
    (is_zero J _).mp ((Line.zeroLocus_map _ e.hom).mpr W.zero)
  exact ⟨⟨X,h⟩,⟨e.hom⟩⟩

instance lines_equivalence : (toLines J r S).IsEquivalence where
  faithful := (linesFull J).faithful
  full := (linesFull J).full
  essSurj := ⟨fun W => by
    obtain ⟨X,⟨p⟩⟩ := linesOnto J W
    exact ⟨X,⟨asIso p⟩⟩⟩

def lineComparison (r : ℕ) [NeZero r] (S : Site) :
    BoundaryOver J r S ≌ LineBoundary J r S :=
  (toLines J r S).asEquivalence

end Gerbe

end LeanK6.Divisibility.RootComparison.Etale
end
