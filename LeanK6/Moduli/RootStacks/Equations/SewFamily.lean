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

public import LeanK6.Moduli.RootStacks.Equations.SewBundle

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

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


omit [NeZero r] in
theorem on_fixed {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {x : Y → RootCurve t r} {y : Y → RootCurve s r} {f : Y → Z}
    (hx : Continuous x) (hy : Continuous y)
    (h : ∀ (C : Tree t) (D : Tree s),
      Continuous (fun z : {z // (x z).tree = C ∧ (y z).tree = D} => f z.val)) :
    Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let V := {w | (x w).tree = (x z).tree ∧ (y w).tree = (y z).tree}
  have a : IsOpen V :=
    ((isOpen_discrete ({(x z).tree} : Set (RootSpace.Label t))).preimage
      (continuous_tree.comp hx)).inter
    ((isOpen_discrete ({(y z).tree} : Set (RootSpace.Label s))).preimage
      (continuous_tree.comp hy))
  exact (continuousOn_iff_continuous_domRestrict.mpr (h _ _)).continuousAt (a.mem_nhds ⟨rfl,rfl⟩)

variable [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
local notation "ht" => (Fact.out : 2 ≤ t)
local notation "hs" => (Fact.out : 2 ≤ s)
local notation "hn" => (Fact.out : 2 ≤ n)


variable (J : Join t s n a)

theorem object_continuous :
    Continuous (fun z : RootCurve t r × RootCurve s r => object J z.1 z.2) := by
  refine on_fixed (x:=Prod.fst) (y:=Prod.snd) continuous_fst continuous_snd ?_
  intro C D
  let Y := {z : RootCurve t r × RootCurve s r // z.1.tree = C ∧ z.2.tree = D}
  let x (z : Y) := Frame.fromCurve z.val.1 z.property.1
  let y (z : Y) := Frame.fromCurve z.val.2 z.property.2
  have a : Continuous (fun z : Y => (x z).curve) :=
    (continuous_subtypeVal.fst : Continuous (fun z : Y => z.val.1)).congr fun z =>
      (Frame.curve_fromCurve _ z.property.1).symm
  have b : Continuous (fun z : Y => (y z).curve) :=
    (continuous_subtypeVal.snd : Continuous (fun z : Y => z.val.2)).congr fun z =>
      (Frame.curve_fromCurve _ z.property.2).symm
  exact (glue_continuous J (x:=x) (y:=y) a b).congr fun z => (fixed_eq J z.property.1 z.property.2).symm

theorem arrow_continuous :
    Continuous (fun z : Arrows t r × Arrows s r =>
      (⟨_,_,arrow J z.1.hom z.2.hom⟩ : Arrows n r)) := by
  refine arrows_continuous
    ((object_continuous J).comp (((atlas t r).source.comp continuous_fst).prodMk
      ((atlas s r).source.comp continuous_snd)))
    ((object_continuous J).comp (((atlas t r).target.comp continuous_fst).prodMk
      ((atlas s r).target.comp continuous_snd))) _ ?_
  intro k
  exact ((line J k).role.continuous (l:=fun z : Arrows t r × Arrows s r => z.1.hom.scale)
    (v:=fun z => z.2.hom.scale) (fun i => (cont_scale i).comp continuous_fst)
    (fun j => (cont_scale j).comp continuous_snd)).congr fun z => (arrow_scale J _ _ k).symm

def family (r : ℕ) [NeZero r] :
    Atlas.Family (atlas t r) (atlas s r) (atlas n r) where
  base := functor J r
  objects := object_continuous J
  arrows := arrow_continuous J

end Sew

end LeanK6.Divisibility.RootAlgebra
end
