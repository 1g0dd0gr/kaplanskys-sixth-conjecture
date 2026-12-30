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

public import LeanK6.Rigidity.Cohomology.Atlas.Punctures
public import Mathlib.Topology.Homotopy.Product

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
The coordinate projections identify the fundamental group of a product of topological
spaces with the product of their fundamental groups.
-/
noncomputable section
open Set Filter Topology
open scoped unitInterval
namespace LeanK6.PeriodMaps.Atlas

variable {X G J : Type*} [TopologicalSpace X] [Group G]


namespace PathClasses

variable {Y : Type*} [TopologicalSpace Y] {x : X} {y : Y}

def pack (p : Path.Homotopic.Quotient x x) : FundamentalGroup X x :=
  FundamentalGroup.fromPath (X := TopCat.of X) (x := x) p

def unpack (g : FundamentalGroup X x) : Path.Homotopic.Quotient x x := g.asHom

@[simp] theorem unpack_pack (p : Path.Homotopic.Quotient x x) : unpack (pack p) = p := rfl

@[simp] theorem pack_unpack (g : FundamentalGroup X x) : pack (unpack g) = g :=
  CategoryTheory.End.ext rfl

theorem unpack_mul (g h : FundamentalGroup X x) :
    unpack (g*h) = (unpack h).trans (unpack g) := rfl

def prod (x : X) (y : Y) :
    (FundamentalGroup X x × FundamentalGroup Y y) ≃* FundamentalGroup (X × Y) (x,y) where
  toFun g := pack (Path.Homotopic.prod (unpack g.1) (unpack g.2))
  invFun g := (pack (Path.Homotopic.projLeft (unpack g)),pack (Path.Homotopic.projRight (unpack g)))
  left_inv := by rintro ⟨a,b⟩; simp
  right_inv := by intro g; simp
  map_mul' := by
    rintro ⟨g,h⟩ ⟨a,b⟩
    apply CategoryTheory.End.ext
    exact (Path.Homotopic.comp_prod_eq_prod_comp (unpack a) (unpack b) (unpack g) (unpack h)).symm

theorem prod_loop (p : Path x x) (q : Path y y) :
    prod x y (loop p,loop q) = loop (p.prod q) := rfl

def pi {Y : J → Type*} [∀ i, TopologicalSpace (Y i)] (y : ∀ i, Y i) :
    (∀ i, FundamentalGroup (Y i) (y i)) ≃* FundamentalGroup (∀ i, Y i) y where
  toFun g := pack (Path.Homotopic.pi (as := y) (bs := y) (fun i => unpack (g i)))
  invFun g := fun i => pack (Path.Homotopic.proj i (unpack g))
  left_inv := by intro g; funext i; simp
  right_inv := by intro g; simp
  map_mul' g h := by
    apply CategoryTheory.End.ext
    exact (Path.Homotopic.comp_pi_eq_pi_comp (as := y) (bs := y) (cs := y)
      (fun i => unpack (h i)) (fun i => unpack (g i))).symm

theorem pi_loop {Y : J → Type*} [∀ i, TopologicalSpace (Y i)] {y : ∀ i, Y i}
    (p : ∀ i, Path (y i) (y i)) :
    pi y (fun i => loop (p i)) = loop (Path.pi (as := y) (bs := y) p) := by
  apply CategoryTheory.End.ext
  exact Path.Homotopic.pi_lift (as := y) (bs := y) p

end PathClasses
end LeanK6.PeriodMaps.Atlas
