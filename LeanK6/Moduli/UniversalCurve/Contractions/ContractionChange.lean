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

structure Change (R : Type) [CommRing R] where
  a : R
  b : R
  c : R
  d : R
  det : IsUnit (a * d - b * c)

namespace Change

variable (M : Change R)

def push (f : R →+* S) : Change S :=
  ⟨f M.a,f M.b,f M.c,f M.d,by simp only [← map_mul,← map_sub]; exact M.det.map f⟩

def act (x : Homogeneous R) : Homogeneous R where
  num := M.a * x.num + M.b * x.den
  den := M.c * x.num + M.d * x.den
  coprime := by
    obtain ⟨u,v,e⟩ := x.coprime
    let z : R := ↑M.det.unit⁻¹
    refine ⟨z * (M.d * u - M.c * v),z * (M.a * v - M.b * u),?_⟩
    linear_combination z * (M.a * M.d - M.b * M.c) * e + M.det.val_inv_mul

theorem push_act (f : R →+* S) (x : Homogeneous R) :
    (M.act x).push f = (M.push f).act (x.push f) := by
  simp only [act,push,Homogeneous.push,map_add,map_mul]

theorem congr {x y : Homogeneous R} (h : x.Agree y) : (M.act x).Agree (M.act y) := by
  simp only [act,Homogeneous.Agree]
  rw [Homogeneous.Agree] at h
  linear_combination (M.a * M.d - M.b * M.c) * h

end Change

namespace Form

variable (P : Form R) (M N : Change R)

def transpose : Form R := ⟨P.a,P.c,P.b,P.d⟩

def left : Form R :=
  ⟨M.d * P.a - M.c * P.c,M.d * P.b - M.c * P.d,
    M.a * P.c - M.b * P.a,M.a * P.d - M.b * P.b⟩

def change : Form R := (((P.left M).transpose).left N).transpose

variable {P} {x y : Homogeneous R}

theorem Primitive.transpose (h : P.Primitive) : P.transpose.Primitive := by
  obtain ⟨u,v,w,t,e⟩ := h
  exact ⟨u,w,v,t,by dsimp [Form.transpose]; linear_combination e⟩

theorem Primitive.left (h : P.Primitive) : (P.left M).Primitive := by
  obtain ⟨u,v,w,t,e⟩ := h
  let z : R := ↑M.det.unit⁻¹
  refine ⟨z * (M.a * u + M.b * w),z * (M.a * v + M.b * t),
    z * (M.c * u + M.d * w),z * (M.c * v + M.d * t),?_⟩
  dsimp only [Form.left]
  linear_combination z * (M.a * M.d - M.b * M.c) * e + M.det.val_inv_mul

theorem Primitive.change (h : P.Primitive) : (P.change M N).Primitive :=
  (((h.left M).transpose).left N).transpose

theorem transpose_zero (h : P.eval x y = 0) : P.transpose.eval y x = 0 := by
  dsimp only [transpose,eval]
  rw [eval] at h
  linear_combination h

theorem left_zero (h : P.eval x y = 0) : (P.left M).eval (M.act x) y = 0 := by
  dsimp only [left,eval,Change.act]
  rw [eval] at h
  linear_combination (M.a * M.d - M.b * M.c) * h

theorem change_zero (h : P.eval x y = 0) :
    (P.change M N).eval (M.act x) (N.act y) = 0 :=
  transpose_zero (left_zero N (transpose_zero (left_zero M h)))

end Form

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
