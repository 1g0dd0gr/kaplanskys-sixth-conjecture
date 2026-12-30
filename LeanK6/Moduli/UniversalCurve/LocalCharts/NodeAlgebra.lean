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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.Parameters
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Flat.Stability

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
open Finset Topology Filter


namespace Windows
open Data.Moving
open Universal
variable {m : ℕ} {R B : Type} [CommRing R] [CommRing B] {T : Tree m}
variable {d : Data m R} {A : Distance m} {i j k : Fin m} {p : Data.Moving d}

namespace NodeAlgebra

open Polynomial

variable (t : R)

def relation : R[X][X] :=
  X^2 - (C X * X - C (C t))

theorem monic : (relation t).Monic := by
  apply monic_X_pow_sub
  apply lt_of_le_of_lt (degree_sub_le _ _)
  exact max_lt (lt_of_le_of_lt (degree_C_mul_X_le _) (by norm_num))
    (lt_of_le_of_lt degree_C_le (by norm_num))

abbrev Ring := AdjoinRoot (relation t)

theorem free : Module.Free R (Ring t) := by
  let := (monic t).free_adjoinRoot
  exact Module.Free.trans (S:=R[X])

theorem finitely_presented : Algebra.FinitePresentation R (Ring t) := inferInstance

def high : Ring t := AdjoinRoot.root (relation t)

def low : Ring t := AdjoinRoot.of (relation t) X - high t

theorem product : high t * low t = algebraMap R (Ring t) t := by
  let f := AdjoinRoot.of (relation t)
  have h : eval₂ f (high t) (relation t) = 0 := AdjoinRoot.eval₂_root _
  change eval₂ f (high t) (X ^ 2 - (C X * X - C (C t))) = 0 at h
  rw [eval₂_sub,eval₂_sub,eval₂_mul,eval₂_C,eval₂_X,eval₂_C,eval₂_pow,eval₂_X] at h
  change high t * (f X - high t) = f (C t)
  linear_combination -h

variable [Algebra R B]

def atPair (x y : B) (e : x * y = algebraMap R B t) : Ring t →ₐ[R] B :=
  AdjoinRoot.liftAlgHom (relation t) (aeval (x+y)) x (by
    rw [relation,eval₂_sub,eval₂_sub,eval₂_mul,eval₂_C,eval₂_X,eval₂_C,eval₂_pow,eval₂_X]
    change x^2 - (aeval (x+y) X * x - aeval (x+y) (C t)) = 0
    rw [aeval_X,aeval_C,← e]
    ring)

theorem at_high (x y : B) (e : x * y = algebraMap R B t) :
    atPair t x y e (high t) = x :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem at_low (x y : B) (e : x * y = algebraMap R B t) :
    atPair t x y e (low t) = y := by
  rw [low,map_sub,at_high,atPair,AdjoinRoot.liftAlgHom_of,aeval_X,add_sub_cancel_left]

theorem ext {f g : Ring t →ₐ[R] B} (h : f (high t) = g (high t))
    (l : f (low t) = g (low t)) : f = g := by
  refine AdjoinRoot.algHom_ext' (Polynomial.algHom_ext ?_) h
  rw [low,map_sub,map_sub,h] at l
  exact sub_left_inj.mp l

end NodeAlgebra

end Windows

end LeanK6.Divisibility.RootAlgebra.Ratios
end
