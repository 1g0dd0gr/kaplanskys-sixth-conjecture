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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionValues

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

open Finset
variable {m : ℕ} {K : Type} [Field K]
variable {T : Tree m} {i j k a b : Fin m} {S U : Cluster m}

namespace Positions

variable (x : Positions T K)

theorem inside (h : i ≠ j) (g : i ≠ a) (l : T.join i a ⊂ T.join i j)
    (e : k ∈ T.join i a) : x.num i k j = 0 := by
  rw [x.num_at h (l.1 e),x.collapse (T.fork g).vertex (T.fork h).vertex l e
    (T.fork g).left,sub_self]

theorem vanished (h : i ≠ j) (g : i ≠ a) (l : T.join i a ⊂ T.join i j) :
    x.num i k j * x.den i k a = 0 := by
  by_cases e : k ∈ T.join i a
  · rw [x.inside h g l e,zero_mul]
  rw [x.absent g e,mul_zero]

theorem chain (h : i ≠ j) (g : i ≠ a) (k : Fin m) :
    x.num i k j * x.den i a j * x.den i k a =
      x.num i a j * x.num i k a * x.den i k j := by
  have hj := T.fork h
  have ha := T.fork g
  by_cases e : T.join i a = T.join i j
  · have ea : a ∈ T.join i j := e ▸ ha.right
    by_cases ek : k ∈ T.join i j
    · simp only [num,den,ite_eq_right h,ite_eq_right g,e,ite_eq_left ea,ite_eq_left ek]
      ring
    have e' : k ∉ T.join i a := by rw [e]; exact ek
    rw [x.absent h ek,x.absent g e',mul_zero,mul_zero]
  rcases T.nested ha.vertex hj.vertex ha.left hj.left with l|l
  · have lt := ssubset_of_subset_of_ne l e
    rw [x.inside h g lt ha.right,mul_right_comm,x.vanished h g lt,zero_mul,zero_mul,zero_mul]
  have lt := ssubset_of_subset_of_ne l (Ne.symm e)
  have ea : a ∉ T.join i j := fun u => lt.2 (ha.le hj.vertex hj.left u)
  rw [x.absent h ea,mul_zero,zero_mul,mul_assoc,x.vanished g h lt,mul_zero]

theorem reciprocal (h : i ≠ j) (g : i ≠ k) :
    x.num i k j * x.num i j k = x.den i k j * x.den i j k := by
  have e := x.chain h g j
  rw [x.one h] at e
  apply mul_left_cancel₀ (x.finite h (T.fork h).right)
  linear_combination -e

def data : Data m K where
  num := x.num
  den := x.den
  coprime := x.pair
  diag i k := by simp [num]
  zero := x.zero
  one := x.one
  reciprocal := x.reciprocal
  flip := x.flip
  chain := x.chain

end Positions

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
