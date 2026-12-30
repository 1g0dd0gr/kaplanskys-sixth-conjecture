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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionChange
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

structure Chart (R : Type) [CommRing R] (D : Distance m) where
  val : Option (Fin m) → R
  unit₀ : IsUnit (val D.b - val D.a)
  unit₁ : IsUnit (val D.b - val none)
  unit₂ : IsUnit (val D.a - val none)

namespace Chart

variable (x : Chart R D)

def push (f : R →+* S) : Chart S D where
  val i := f (x.val i)
  unit₀ := by rw [← map_sub]; exact x.unit₀.map f
  unit₁ := by rw [← map_sub]; exact x.unit₁.map f
  unit₂ := by rw [← map_sub]; exact x.unit₂.map f

def normalize : Change R where
  a := x.val D.b - x.val none
  b := -(x.val D.b - x.val none) * x.val D.a
  c := x.val D.b - x.val D.a
  d := -(x.val D.b - x.val D.a) * x.val none
  det := by
    convert (x.unit₁.mul x.unit₀).mul x.unit₂ using 1
    ring

def axis : Axis R D where
  val i := x.normalize.act (.affine (x.val i))
  zero := by dsimp only [normalize,Change.act,Homogeneous.affine]; ring
  one := by dsimp only [normalize,Change.act,Homogeneous.affine]; ring
  apex := by dsimp only [normalize,Change.act,Homogeneous.affine]; ring

theorem push_normalize (f : R →+* S) : (x.push f).normalize = x.normalize.push f := by
  simp only [push,normalize,Change.push,map_neg,map_sub,map_mul]

theorem push_axis (f : R →+* S) : (x.push f).axis = x.axis.push f := by
  simp only [axis,push_normalize,Axis.push,Change.push_act]
  simp only [push,Homogeneous.affine,Homogeneous.push,map_one]

variable {x} {y : Chart R E} {P : Form R}

theorem related (hP : P.Primitive)
    (e : ∀ i, P.eval (.affine (x.val i)) (.affine (y.val i)) = 0) :
    x.axis.Related y.axis :=
  ⟨P.change x.normalize y.normalize,hP.change _ _,fun i => Form.change_zero _ _ (e i)⟩

theorem linked {u v : Homogeneous R} (hP : P.Primitive)
    (e : ∀ i, P.eval (.affine (x.val i)) (.affine (y.val i)) = 0)
    (g : P.eval u v = 0) :
    x.axis.Linked y.axis (x.normalize.act u) (y.normalize.act v) :=
  ⟨P.change x.normalize y.normalize,hP.change _ _,fun i => Form.change_zero _ _ (e i),
    Form.change_zero _ _ g⟩

end Chart

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
