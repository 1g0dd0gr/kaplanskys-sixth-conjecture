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

public import LeanK6.Moduli.UniversalCurve.LineBundles.LineCoverPolynomial

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 175000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios.Contraction
open scoped Classical

open Polynomial

variable {K U V W : Type} [Field K] [CommRing U] [CommRing V] [CommRing W]
    [Algebra K U] [Algebra K V] [Algebra K W]

namespace LineCover
variable {f g H P Q : K[X]}

variable {x y : W} (h : x * y = 1)
include h

theorem reflect_eval (p : K[X]) {N : ℕ} (hp : p.natDegree ≤ N) :
    aeval x (p.reflect N) = aeval y p * x ^ N := by
  let : Invertible x := ⟨y,(mul_comm y x).trans h,h⟩
  have a : (p.reflect N).natDegree ≤ N :=
    natDegree_reflect_le.trans (max_le le_rfl hp)
  have b := eval₂_reflect_mul_pow (algebraMap K W) x N (p.reflect N) a
  rw [reflect_reflect] at b
  exact b.symm

theorem injective_inverse (a : Function.Injective (aeval (R:=K) x)) :
    Function.Injective (aeval (R:=K) y) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p e
  apply (reflect_eq_zero_iff (N:=p.natDegree)).mp
  apply a
  rw [reflect_eval h p le_rfl,e,zero_mul,map_zero]

theorem denominator_eval (g : K[X]) (n : ℕ) :
    aeval x (X * g.reverse) ^ n =
      aeval y g ^ n * x ^ (n * (g.natDegree + 1)) := by
  rw [map_mul,aeval_X,reverse,reflect_eval h g le_rfl,Nat.mul_comm n, pow_mul,pow_succ,
    ← mul_pow]
  ring

theorem convert_right {n : ℕ} {p : K[X]}
    (hp : p.natDegree ≤ n * (g.natDegree + 1)) (z : W) (e : z * aeval y g ^ n = aeval y p) :
    z * aeval x (X * g.reverse) ^ n =
      aeval x (p.reflect (n * (g.natDegree + 1))) := by
  rw [denominator_eval h,← mul_assoc,e,reflect_eval h p hp]

end LineCover

end LeanK6.Divisibility.RootAlgebra.Ratios.Contraction
end
