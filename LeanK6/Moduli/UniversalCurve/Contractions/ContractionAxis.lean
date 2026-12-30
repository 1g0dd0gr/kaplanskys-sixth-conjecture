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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionForm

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
variable {m : ℕ} {D E : Distance m} {i j k : Fin m}

structure Axis (R : Type) [CommRing R] (D : Distance m) where
  val : Option (Fin m) → Homogeneous R
  zero : (val D.a).num = 0
  one : (val D.b).num = (val D.b).den
  apex : (val none).den = 0

namespace Axis

def push (x : Axis R D) (f : R →+* S) : Axis S D where
  val i := (x.val i).push f
  zero := by simp only [Homogeneous.push,x.zero,map_zero]
  one := by simp only [Homogeneous.push,x.one]
  apex := by simp only [Homogeneous.push,x.apex,map_zero]

def Related (x : Axis R D) (y : Axis R E) : Prop :=
  ∃ P : Form R, P.Primitive ∧ ∀ i, P.eval (x.val i) (y.val i) = 0

def Linked (x : Axis R D) (y : Axis R E) (u v : Homogeneous R) : Prop :=
  ∃ P : Form R, P.Primitive ∧ (∀ i, P.eval (x.val i) (y.val i) = 0) ∧ P.eval u v = 0

variable {x : Axis R D} {y : Axis R E} {u v : Homogeneous R}

theorem Related.atPoint (h : x.Related y) (k : Option (Fin m)) :
    x.Linked y (x.val k) (y.val k) := by
  obtain ⟨P,hP,e⟩ := h
  exact ⟨P,hP,e,e k⟩

theorem Linked.related (h : x.Linked y u v) : x.Related y := by
  obtain ⟨P,hP,e,_⟩ := h
  exact ⟨P,hP,e⟩

theorem Linked.chain (h : x.Linked y u v) (ha : D.a = E.a) :
    u.num * (x.val E.b).den * v.den = (x.val E.b).num * v.num * u.den := by
  obtain ⟨P,hP,e,g⟩ := h
  exact Form.incidence hP (Form.apex (e _) x.apex y.apex)
    (Form.origin (e _) x.zero (ha.symm ▸ y.zero : (y.val D.a).num = 0)) (e _) y.one g

theorem Linked.unique {y : Axis R D} (h : x.Linked y u v) : u.Agree v := by
  have hden := (x.val D.b).go_affine
    (((x.val D.b).agree_affine 1).mpr (x.one.trans (one_mul _).symm))
  have g := h.chain rfl
  rw [x.one] at g
  rw [Homogeneous.Agree]
  apply hden.mul_right_inj.mp
  linear_combination g

theorem Related.unique {y : Axis R D} (h : x.Related y) (k : Option (Fin m)) :
    (x.val k).Agree (y.val k) :=
  (h.atPoint k).unique

def flip (u : Homogeneous R) : Homogeneous R :=
  ⟨u.den - u.num,u.den,by
    obtain ⟨a,b,h⟩ := u.coprime
    exact ⟨-a,b+a,by linear_combination h⟩⟩

def reverse (x : Axis R D) : Axis R ⟨D.b,D.a,D.ne.symm⟩ where
  val k := flip (x.val k)
  zero := by simp only [flip,x.one,sub_self]
  one := by simp only [flip,x.zero,sub_zero]
  apex := x.apex

theorem Linked.reverse (h : x.Linked y u v) : x.reverse.Linked y (flip u) v := by
  obtain ⟨P,hP,e,g⟩ := h
  let Q : Form R := ⟨-P.a,-P.b,P.a + P.c,P.b + P.d⟩
  have aux (u v : Homogeneous R) : Q.eval (flip u) v = P.eval u v := by
    dsimp [Q,Form.eval,flip]
    ring
  refine ⟨Q,?_,fun k => (aux _ _).trans (e k),(aux _ _).trans g⟩
  obtain ⟨a,b,c,d,k⟩ := hP
  exact ⟨c-a,d-b,c,d,by dsimp [Q]; linear_combination k⟩

theorem Linked.swap {y : Axis R ⟨D.b,D.a,D.ne.symm⟩} (h : x.Linked y u v) :
    (u.den - u.num) * v.den = v.num * u.den :=
  h.reverse.unique

theorem Related.reciprocal (h : x.Related y) (ha : D.a = E.a) :
    (x.val E.b).num * (y.val D.b).num = (x.val E.b).den * (y.val D.b).den := by
  have hden := (x.val D.b).go_affine
    (((x.val D.b).agree_affine 1).mpr (x.one.trans (one_mul _).symm))
  have g := (h.atPoint D.b).chain ha
  rw [x.one] at g
  apply hden.mul_right_inj.mp
  linear_combination -g

end Axis

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
