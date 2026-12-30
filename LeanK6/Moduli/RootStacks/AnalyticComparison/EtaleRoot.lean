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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.EtaleStack
public import LeanK6.Moduli.RootStacks.AnalyticComparison.EtaleArrow
public import LeanK6.Moduli.RootStacks.Equations.Finite

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical

variable {S T U V : Site}

open RootAlgebra
variable {m r : ℕ}

def charts (m r : ℕ) (i : TreeIndex m) : Site := SiteCover.spec (chart (tree i) r)

abbrev Local (m r : ℕ) (S : Site) := Coordinates (charts m r) S

def read (x : Local m r S) : Slice (tree x.index) r S.unop :=
  (Slice.universal _ _).push x.point.unop.hom.toRingHom

theorem read_pull (x : Local m r S) (f : T ⟶ S) :
    read (x.pull f) = (read x).push f.unop.hom.toRingHom := rfl

variable [Fact (2 ≤ m)]

instance localGroupoid (S : Site) : Groupoid.{0} (Local m r S) where
  Hom x y := Slice.Arrow (read x) (read y)
  id x := Slice.Arrow.id (read x)
  comp := Slice.Arrow.join
  inv := Slice.Arrow.inverse
  id_comp := Slice.Arrow.id_join
  comp_id := Slice.Arrow.join_id
  assoc := Slice.Arrow.assoc
  inv_comp := Slice.Arrow.inv_join
  comp_inv := Slice.Arrow.join_inv

def roots (m r : ℕ) [Fact (2 ≤ m)] : Atlas where
  I := TreeIndex m
  C := charts m r
  cat S := localGroupoid S
  map {_ _} f {_ _} p := Slice.Arrow.push f.unop.hom p
  map_id f x := Slice.Arrow.push_id f.unop.hom (read x)
  map_comp {_ _} f {_ _ _} p q := Slice.Arrow.push_join f.unop.hom p q
  unit := Slice.Arrow.push_refl
  chain {_ _ _} f g {_ _} p := Slice.Arrow.push_comp f.unop.hom g.unop.hom p

variable [NeZero r]

instance prestack : (roots m r).Prestack where
  unique {_ _} h {_ _} a b e := arrow_unique h a b e
  glue {_ _} h {x y} p := arrow_glue (x:=read x) (y:=read y) h (fun f e => p.app f e)
    (fun f e g => p.res f e g)

def rootStack (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] : StackOnSite.{1,1} etaleTopology :=
  (roots m r).stack

theorem root_descent (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    (rootStack m r).F.IsStack etaleTopology :=
  (rootStack m r).descent

def onPoints (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    Local m r SiteCover.complexPoint ≌ (rootStack m r).space.fiber ℂ :=
  (roots m r).chartPoints

theorem etale_local (s : (rootStack m r).space.fiber S.unop) :
    ∃ R : Sieve S, R ∈ etaleTopology S ∧ ∀ {T : Site} (f : T ⟶ S),
      R f → ∃ x : Local m r T, Nonempty (Section.single (A:=roots m r) x ≅
        (show Section (roots m r) S from s).restrict f) :=
  Section.locally_chart (A:=roots m r) s

end LeanK6.Divisibility.RootComparison.Etale
end
