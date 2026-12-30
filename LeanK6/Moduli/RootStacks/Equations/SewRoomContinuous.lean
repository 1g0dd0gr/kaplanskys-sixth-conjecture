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

public import LeanK6.Moduli.RootStacks.Equations.SewRoom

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
 
open Filter Topology
variable [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
local notation "ht" => (Fact.out : 2 ≤ t)
local notation "hs" => (Fact.out : 2 ≤ s)
local notation "hn" => (Fact.out : 2 ≤ n)

variable (J : Join t s n a)
variable {x x' : Room t r} {y y' : Room s r}


theorem correction_continuous (k : Index n) :
    Continuous (fun z : Room t r × Room s r =>
      ((line J k).corr (grafted J z.1.base.tree z.2.base.tree)).lift z.1.label.proj z.2.label.proj) := by
  refine on_fixed (x:=fun z => z.1.base) (y:=fun z => z.2.base)
    (Room.cont_base.comp continuous_fst) (Room.cont_base.comp continuous_snd) ?_
  intro C D
  let Y := {z : Room t r × Room s r // z.1.base.tree = C ∧ z.2.base.tree = D}
  let p (z : Y) := z.val.1.label.proj
  let q (z : Y) := z.val.2.label.proj
  have cp : Continuous p := Labelled.isCoveringMap.continuous.comp
    (Room.cont_label.comp continuous_subtypeVal.fst)
  have cq : Continuous q := Labelled.isCoveringMap.continuous.comp
    (Room.cont_label.comp continuous_subtypeVal.snd)
  have h (z : Y) : p z ∈ C.vicinity := by rw [← z.property.1]; exact belongs_base _
  have b (z : Y) : q z ∈ D.vicinity := by rw [← z.property.2]; exact belongs_base _
  have c : Continuous (fun z : Y => ((line J k).corr (grafted J C D)).lift (p z) (q z)) :=
    continuous_iff_continuousAt.mpr fun z =>
      (((line J k).corr (grafted J C D)).continuous (h z) (b z)).comp
        (f:=fun a => (p a,q a)) (cp.prodMk cq).continuousAt
  exact c.congr fun z => congrArg₂
    (fun A B => ((line J k).corr (grafted J A B)).lift (p z) (q z))
    z.property.1.symm z.property.2.symm

theorem room_continuous : Continuous (fun z : Room t r × Room s r => room J z.1 z.2) := by
  apply Room.continuous
  · exact (object_continuous J).comp
      ((Room.cont_base.comp continuous_fst).prodMk (Room.cont_base.comp continuous_snd))
  · exact J.glue_continuous.comp
      ((Room.cont_label.comp continuous_fst).prodMk (Room.cont_label.comp continuous_snd))
  · have c : Continuous (fun z : RootSpace.Label t × RootSpace.Label s =>
        (show RootSpace.Label n from whole J z.1 z.2)) := continuous_of_discreteTopology
    exact c.comp (((continuous_tree.comp Room.cont_base).comp continuous_fst).prodMk
      ((continuous_tree.comp Room.cont_base).comp continuous_snd))
  intro k
  have v := (line J k).role.continuous
    (l:=fun z : Room t r × Room s r => (adjust z.1).scale)
    (v:=fun z => (adjust z.2).scale)
    (fun i => (adjust_continuous i).comp continuous_fst)
    (fun j => (adjust_continuous j).comp continuous_snd)
  refine ((correction_continuous J k).mul v).congr fun z => ?_
  rw [room_scale]
  exact congrArg (fun a => _ * a) (congrArg₂ (line J k).role.eval
    ((funext (aligned_scale z.1)).symm) ((funext (aligned_scale z.2)).symm))

end Sew

end LeanK6.Divisibility.RootAlgebra
end
