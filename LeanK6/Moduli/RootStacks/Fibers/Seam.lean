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

public import LeanK6.Moduli.RootStacks.Fibers.Tangent

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset Topology Filter


variable {m r : ℕ} {T U : Tree m}
variable {R S : Type} [CommRing R] [CommRing S]
variable {i j k a b : Fin m} {u v w : R}

namespace Data

namespace Moving

variable {d : Data m R}

structure Seam (d : Data m R) where
  side : Cluster m
  i : Fin m
  j : Fin m
  k : Fin m
  ij : i ≠ j
  ik : i ≠ k
  first : i ∈ side
  second : j ∈ side
  other : k ∉ side
  lower : ∀ ⦃a⦄, a ∈ side → d.Reads i a j (d.read i a j)
  upper : ∀ ⦃a⦄, a ∉ side → d.Reads i k a (d.read i k a)
  parameter : d.Reads i j k (d.read i j k)

namespace Seam

variable (C : Seam d)

def ofTree (h : d.Fits T) (V : T.Node) : Seam d where
  side := V.val.val
  i := (axis V).i
  j := (axis V).j
  k := (axis V).k
  ij := (axis V).below.ne
  ik := (axis V).above.ne
  first := (axis V).below.left
  second := (axis V).below.right
  other hk := (axis V).above.split (T.constant V.val.property (T.parent V).property
    (T.parent_above V) (axis V).below.left hk)
  lower _ g := h.finite (axis V).below g
  upper a g := by
    let A := axis V
    have e : A.i ≠ a := fun t => g (t ▸ A.below.left)
    have f := T.fork e
    have sub := (T.nested V.val.property f.vertex A.below.left f.left).resolve_right
      fun l => g (l f.right)
    have up := T.parent_le V (T:=⟨_,f.vertex⟩) ⟨sub,fun l => g (l f.right)⟩
    exact reads (h _ _ e _ (up A.above.right))
  parameter := h.finite (axis V).above ((T.parent_above V).1 (axis V).below.right)

def t := d.read C.i C.j C.k

def low (a : Fin m) := d.read C.i a C.j

def invHigh (b : Fin m) := d.read C.i C.k b

theorem outside (e : a ∉ C.side) : C.i ≠ a := fun r => e (r ▸ C.first)

theorem separated (ha : a ∈ C.side) (hb : b ∉ C.side) : a ≠ b :=
  fun r => hb (r ▸ ha)

theorem project_below (ha : a ∈ C.side) :
    d.Reads C.i a C.k (C.t * C.low a) :=
  C.parameter.mul (C.lower ha) C.ik C.ij

theorem cross (ha : a ∈ C.side) (hb : b ∉ C.side) :
    d.Reads C.i a b (C.invHigh b * (C.t * C.low a)) :=
  (C.upper hb).mul (C.project_below ha) (C.outside hb) C.ik

theorem external (ha : a ∈ C.side) (hb : b ∉ C.side) :
    d.den b C.i a = (1 - C.invHigh b * (C.t * C.low a)) * d.num b C.i a := by
  have r := (C.cross ha hb).flip (C.outside hb)
  apply r.unit.mul_right_inj.mp
  rw [← d.reciprocal (Ne.symm (C.outside hb)) (Ne.symm (C.separated ha hb)),r]
  ring

theorem upper_law (ha : a ∉ C.side) (hb : b ∉ C.side) :
    C.invHigh a * d.den C.i b a = d.num C.i b a * C.invHigh b :=
  coordinate_chain (p:=marked d (some C.k)) (C.outside ha) (C.outside hb)
    (C.upper ha) (C.upper hb)

theorem lower_law (ha : a ∈ C.side) (hb : b ∈ C.side) (hc : k ∈ C.side) (g : a ≠ b) :
    (C.low k - C.low a) * d.den a k b = d.num a k b * (C.low b - C.low a) :=
  difference C.ij g (C.lower ha) (C.lower hb) (C.lower hc)

end Seam
end Moving

end Data

end LeanK6.Divisibility.RootAlgebra.Ratios
end
