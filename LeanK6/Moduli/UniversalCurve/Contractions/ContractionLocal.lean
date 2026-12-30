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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionAxis

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open CategoryTheory Opposite Algebraic.Fibered

namespace Contraction

variable {R S : Type} [CommRing R] [CommRing S]
variable {m : ℕ} {D E : Distance m}

namespace Axis

def LocalLink (x : Axis R D) (y : Axis R E) (u v : Homogeneous R) : Prop :=
  ∀ a b : R, (∀ ⦃S : Type⦄ [CommRing S] (f : R →+* S),
    (x.push f).Linked (y.push f) (u.push f) (v.push f) → f a = f b) → a = b

def LocalRelation (x : Axis R D) (y : Axis R E) : Prop :=
  ∀ k, x.LocalLink y (x.val k) (y.val k)

variable {x : Axis R D} {y : Axis R E} {u v : Homogeneous R}

theorem Linked.localLink (h : x.Linked y u v) : x.LocalLink y u v := by
  intro a b e
  exact e (RingHom.id R) h

theorem Related.localRelation (h : x.Related y) : x.LocalRelation y :=
  fun k => (h.atPoint k).localLink

theorem LocalLink.chain (h : x.LocalLink y u v) (ha : D.a = E.a) :
    u.num * (x.val E.b).den * v.den = (x.val E.b).num * v.num * u.den := by
  apply h
  intro S _ f g
  simp only [map_mul]
  exact g.chain ha

theorem LocalLink.swap {y : Axis R ⟨D.b,D.a,D.ne.symm⟩} (h : x.LocalLink y u v) :
    (u.den - u.num) * v.den = v.num * u.den := by
  apply h
  intro S _ f g
  simp only [map_mul,map_sub]
  exact g.swap

theorem LocalLink.unique {y : Axis R D} (h : x.LocalLink y u v) : u.Agree v := by
  apply h
  intro S _ f g
  simp only [map_mul]
  exact g.unique

theorem LocalRelation.unique {y : Axis R D} (h : x.LocalRelation y) (k : Option (Fin m)) :
    (x.val k).Agree (y.val k) := (h k).unique

theorem LocalRelation.reciprocal (h : x.LocalRelation y) (ha : D.a = E.a) :
    (x.val E.b).num * (y.val D.b).num = (x.val E.b).den * (y.val D.b).den := by
  apply h none
  intro S _ f g
  simp only [map_mul]
  exact g.related.reciprocal ha

end Axis

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
