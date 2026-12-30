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

public import LeanK6.Moduli.RootStacks.Equations.Reads

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
variable {m r : ℕ} {T : Tree m}
variable {R S : Type} [CommRing R] [CommRing S]

open LeanK6.PeriodMaps.Spheres
namespace Coarse

variable {i j k a b : Fin m} {q : Coarse T R} {u v w : R}


theorem reciprocal_complex_of_finite (q : Coarse T ℂ) (h : i ≠ j) (g : i ≠ k)
    (e : q.curve.coords i j k ≠ OnePoint.infty) :
    q.num i k j * q.num i j k = q.den i k j * q.den i j k := by
  obtain ⟨u,r⟩ := Reads.of_unit (q:=q) (i:=i) (k:=j) (j:=k)
    ((q.fraction_finite i j k).mpr (mem_support.mpr e))
  have a : quot (q.num i k j) (q.den i k j) = quot 1 u := by
    rw [← (Reads.complex.mp r).2]
    exact (q.fraction_complex i k j).symm.trans (Tree.reciprocal h g e)
  rw [r,← mul_assoc,cross_eq a,one_mul]

theorem reciprocal_complex (q : Coarse T ℂ) (h : i ≠ j) (g : i ≠ k) :
    q.num i k j * q.num i j k = q.den i k j * q.den i j k := by
  obtain ⟨U,⟨f,hk⟩|⟨f,hj⟩⟩ := T.common h k
  · rw [mul_comm,mul_comm (q.den _ _ _)]
    exact q.reciprocal_complex_of_finite g h (locus_finite q.curve_mem (U:=U) f hk)
  exact q.reciprocal_complex_of_finite h g (locus_finite q.curve_mem (U:=U) f hj)

theorem reciprocal [Algebra ℂ R] (q : Coarse T R) (h : i ≠ j) (g : i ≠ k) :
    q.num i k j * q.num i j k = q.den i k j * q.den i j k := by
  obtain ⟨A,_,_,d,x,f,rfl⟩ := q.generic
  have eq : x.num i k j * x.num i j k = x.den i k j * x.den i j k := by
    apply d.equal
    intro t
    simp only [map_mul,num_map,den_map]
    exact (x.push t).reciprocal_complex h g
  simpa only [map_mul,num_map,den_map] using congrArg f eq

end Coarse

end LeanK6.Divisibility.RootAlgebra
end
