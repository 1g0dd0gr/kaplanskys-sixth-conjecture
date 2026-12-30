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

public import LeanK6.TensorNorms.TensorTrees.Root
public import LeanK6.TensorNorms.TensorTrees.Product
public import LeanK6.TensorNorms.TensorTrees.Sum
public import LeanK6.InvariantTensors.StructureConstants.Display
public import LeanK6.TensorNorms.FiniteSubsets.Words

/-! # Matrix units indexed by one fixed binary tree on each word -/
@[expose] public section
noncomputable section
namespace LeanK6.Tree
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
open LeanK6.Simple LeanK6.Fusion LeanK6.Exhaust LeanK6.Rigidity LeanK6.Structure
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local implicit_reducible] W.obj Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra
set_option maxHeartbeats 200000

variable {S K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι K H} [Fintype S] [DecidableEq S]
    (hb : Fits b t) (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
    (L : S → Letter.{0} t (read b)) (D : Shape S) (F : Rules S)

abbrev multiplicity (a c d : S) := F.n (a,c,d)

def copies : W S → Copies S
  | .atom a => .singleton a
  | .unit => .singleton D.unit
  | .tensor x y => (copies x).product (copies y) (multiplicity F)
  | .dual x => (copies x).flip D.dual
  | .sum x => .together (fun i => copies (x i))

/-- The variable data are the trivalent bases and the scalar coordinates
on the leaves. The structural morphisms themselves stay fixed. -/
structure Setup where
  legal : Legal b hb hs
  family : Family L
  inv : Function.Involutive D.dual
  eta : Iso (L D.unit) (unit b hb)
  q : ∀ a, Iso (L (D.dual a)) (dual b hb hs (L a))
  tri : Trivalent F (fun a => (L a).V) K
  hu : ∀ a c d i, tri.u a c d i ∈ Maps (L d) (tensor b hb (L a) (L c))
  hp : ∀ a c d i, tri.p a c d i ∈ Maps (tensor b hb (L a) (L c)) (L d)
  z : S → Kˣ

namespace Setup

variable {hb hs L D F} (P : Setup hb hs L D F)

def branch (a c : S) :
    Frame (Copies.family (multiplicity F a c)) L (tensor b hb (L a) (L c)) where
  u := P.tri.u a c
  p := P.tri.p a c
  hu := P.hu a c
  hp := P.hp a c
  dual := P.tri.dual a c
  complete := P.tri.complete a c

def atWord : (w : W S) → Frame (copies D F w) L (W.obj hs L hb w)
  | .atom a => Frame.root a (Frame.scaled (L a) (P.z a))
  | .unit => Frame.root D.unit P.eta
  | .tensor x y => Frame.graft P.branch (atWord x) (atWord y) P.family
  | .dual x => Frame.flipped D.dual P.inv P.legal P.q (atWord x)
  | .sum x => Frame.joint P.legal (fun i => atWord (x i))

abbrev basis (u v : W S) := (P.atWord u).basis (P.atWord v) P.family

end Setup
end LeanK6.Tree
