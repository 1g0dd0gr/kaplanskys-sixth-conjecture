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

public import LeanK6.Moduli.UniversalCurve.Representability.Homogeneous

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

structure Form (R : Type) where
  a : R
  b : R
  c : R
  d : R

namespace Form

variable (P : Form R)

def eval (x y : Homogeneous R) : R :=
  P.a * x.num * y.num + P.b * x.num * y.den +
    P.c * x.den * y.num + P.d * x.den * y.den

def Primitive : Prop :=
  ∃ u v w t : R, u * P.a + v * P.b + w * P.c + t * P.d = 1

def push (f : R →+* S) : Form S := ⟨f P.a,f P.b,f P.c,f P.d⟩

variable {P} {x y x' y' : Homogeneous R}

theorem Primitive.push (h : P.Primitive) (f : R →+* S) : (P.push f).Primitive := by
  obtain ⟨u,v,w,t,e⟩ := h
  exact ⟨f u,f v,f w,f t,by simp only [Form.push,← map_mul,← map_add,e,map_one]⟩

theorem push_zero (h : P.eval x y = 0) (f : R →+* S) :
    (P.push f).eval (x.push f) (y.push f) = 0 := by
  simp only [eval,Form.push,Homogeneous.push,← map_mul,← map_add]
  exact (congrArg f h).trans (map_zero f)

theorem congr (h : P.eval x y = 0) (hx : x.Agree x') (hy : y.Agree y') :
    P.eval x' y' = 0 := by
  obtain ⟨u,e,g⟩ := hx.scale
  obtain ⟨v,l,k⟩ := hy.scale
  rw [eval,e,g,l,k]
  rw [eval] at h
  linear_combination (u.val * v.val) * h

theorem apex (h : P.eval x y = 0) (hx : x.den = 0) (hy : y.den = 0) : P.a = 0 := by
  have u := x.go_infinity (x.agree_infinity.mpr hx)
  have v := y.go_infinity (y.agree_infinity.mpr hy)
  simp only [eval,hx,hy,mul_zero,zero_mul,add_zero] at h
  exact u.mul_left_inj.mp ((v.mul_left_inj.mp (h.trans (zero_mul _).symm)).trans (zero_mul _).symm)

theorem origin (h : P.eval x y = 0) (hx : x.num = 0) (hy : y.num = 0) : P.d = 0 := by
  have u := x.go_affine ((x.agree_affine 0).mpr (hx.trans (zero_mul _).symm))
  have v := y.go_affine ((y.agree_affine 0).mpr (hy.trans (zero_mul _).symm))
  simp only [eval,hx,hy,mul_zero,zero_mul,zero_add] at h
  exact u.mul_left_inj.mp ((v.mul_left_inj.mp (h.trans (zero_mul _).symm)).trans (zero_mul _).symm)

theorem incidence (hp : P.Primitive) (ha : P.a = 0) (hd : P.d = 0)
    (h : P.eval x y = 0) (hy : y.num = y.den) (g : P.eval x' y' = 0) :
    x'.num * x.den * y'.den = x.num * y'.num * x'.den := by
  obtain ⟨u,v,w,t,hp⟩ := hp
  have hbc : IsCoprime P.b (-P.c) := by
    rw [ha,hd] at hp
    exact ⟨v,-w,by linear_combination hp⟩
  have hy' := y.go_affine ((y.agree_affine 1).mpr (hy.trans (one_mul _).symm))
  have hxy : P.b * x.num = x.den * (-P.c) := by
    rw [eval,ha,hd,hy] at h
    apply hy'.mul_left_inj.mp
    linear_combination h
  obtain ⟨z,hz,kz⟩ := Data.proportional hbc x.coprime.symm hxy
  rw [eval,ha,hd] at g
  rw [hz,kz]
  linear_combination z.val * g

end Form

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
