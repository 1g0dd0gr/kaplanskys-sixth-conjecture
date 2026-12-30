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

public import LeanK6.Moduli.RootStacks.Ratios.LineSquare
public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchNormalization

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 35000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory Opposite Bicategory Algebraic.Fibered RootComparison.Etale

variable {m r : ℕ} {S T U V : Site}


namespace Line
open Clutching

variable [Fact (2 ≤ m)] [NeZero r]

namespace LineBundleRootData
variable (Z : LineBundleRootData m r S)

def domain : Sieve S := Z.left.domain ⊓ Z.right.domain

theorem cover : domain Z ∈ etaleTopology S :=
  etaleTopology.intersection_covering Z.left.cover Z.right.cover

def payload (f : T ⟶ S) (h : domain Z f) : Framed m r T where
  tree := tree (Z.left.obj f h.1).index
  value :=
    { base := (read (Z.left.obj f h.1)).base
      coeff := scalar Z.hom f h.1 h.2
      sectionVal := coord (Z.right.obj f h.2)
      power := by
        intro k
        have e := scalar_sections Z.hom f h.1 h.2 k
        rw [tensor_coord,bundle_coord,← Ordinary.sectionVal] at e
        exact e
      mark := fun _ => rfl }

theorem common (f : T ⟶ S) (h : domain Z f) (g : U ⟶ T) :
    ((payload Z f h).pull g).value.base.Common
      (payload Z (g ≫ f) ((domain Z).downward_closed h g)).value.base := by
  let x : Local m 1 T := Z.left.obj f h.1
  let y : Local m 1 U := Z.left.obj (g ≫ f) (Z.left.domain.downward_closed h.1 g)
  change ((read x).base.push g.unop.hom.toRingHom).Common (read y).base
  rw [← Slice.base_push,← read_pull]
  exact (show Slice.Arrow (read (x.pull g)) (read y) from Z.left.change f h.1 g).base

theorem weight (f : T ⟶ S) (h : domain Z f) (g : U ⟶ T) (k : Index m) :
    localScale (Z.left.change f h.1 g) k = (common Z f h g).weight Fact.out k :=
  linear (x:=read ((Z.left.obj f h.1).pull g))
    (y:=read (Z.left.obj (g ≫ f) (Z.left.domain.downward_closed h.1 g)))
    (Z.left.change f h.1 g)
    (Slice.base_push g.unop.hom.toRingHom (read (Z.left.obj f h.1))) rfl (common Z f h g) k

def change (f : T ⟶ S) (h : domain Z f) (g : U ⟶ T) :
    (payload Z f h).pull g ⟶ payload Z (g ≫ f) ((domain Z).downward_closed h g) where
  base := common Z f h g
  scale := scale (Z.right.change f h.2 g)
  linear k := by
    have e := scalar_change Z.hom f h.1 h.2 g k
    rw [tensor_change,bundle_change,weight Z f h g k] at e
    exact e
  sections k := (sections (Z.right.change f h.2 g) k).trans (coord_pull _ _ _)

end LineBundleRootData
end Line

end LeanK6.Divisibility.RootAlgebra.Ratios
end
