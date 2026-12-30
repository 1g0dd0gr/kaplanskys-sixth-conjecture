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

public import LeanK6.Rigidity.StableArcs.MarkModel

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 6400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.MonodromyArithmetic.StableArc
open RootAlgebra RootAlgebra.Ratios
open Moduli Moduli.Tree
open scoped Classical
open Finset

variable {m : ℕ} {i j k a b : Fin m} {R : Type} [CommRing R]


namespace Marked.Model
open Polynomial
variable {M : Marked m} {v : Option (Fin m) → ℂˣ} (Y : M.Model v)
variable (i : Option (Fin m)) (l : ℕ)

def extended (z : Option (Fin m)) : ℂ[X] :=
  C (Y.frame.coeff (.inl z) : ℂ) * if z = i then X ^ l else 1

theorem restrict [Algebra ℂ R] (t : Rˣ) (z : Option (Fin m)) :
    aeval (t : R) (Y.extended i l z) = ((Y.punctured i l t).coeff (.inl z) : R) := by
  by_cases h : z = i <;> simp [extended,punctured,withVectors,coefficient,h]

theorem locus : Ideal.span {Y.extended i l i} = Ideal.span ({X ^ l} : Set ℂ[X]) := by
  rw [extended,ite_eq_left rfl,Ideal.span_singleton_mul_left_unit
    ((Y.frame.coeff (.inl i)).isUnit.map (C : ℂ →+* ℂ[X]))]

theorem other {z : Option (Fin m)} (h : z ≠ i) : IsUnit (Y.extended i l z) := by
  rw [extended,ite_eq_right h,mul_one]
  exact (Y.frame.coeff (.inl z)).isUnit.map C

def tangent (z : Option (Fin m)) : ℂ[X] :=
  let A := M.chartAt z
  let q := M.evalAt (Ratios.Data.coordinates Y.frame.base) z
  Y.extended i l z * C A.d * C (Ratios.Data.invUnit (A.a - q * A.b))

theorem tangent_eval (t : ℂˣ) (z : Option (Fin m)) :
    (Y.tangent i l z).eval t.val = (v z : ℂ) * if z = i then (t : ℂ) ^ l else 1 := by
  have e : (Y.extended i l z).eval t.val = ((Y.punctured i l t).coeff (.inl z) : ℂ) :=
    Y.restrict i l t z
  simp only [tangent,eval_mul,eval_C,e]
  exact (M.chartAt z).retract_eq (Y.jets i l t z)

end Marked.Model

end LeanK6.Divisibility.MonodromyArithmetic.StableArc
end
