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

public import LeanK6.Moduli.UniversalCurve.Deformations.SoclePolynomial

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


namespace Models.Socle

open Polynomial Windows.NodeAlgebra

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {x a b : A}

def Cleared (R : Type) [CommRing R] [Algebra R A] (x b : A) : Prop :=
  ∃ n : ℕ, ∃ p : R[X], b * x ^ n = aeval x p

theorem Cleared.add (ha : Cleared R x a) (hb : Cleared R x b) : Cleared R x (a+b) := by
  obtain ⟨n,p,ep⟩ := ha
  obtain ⟨m,q,eq⟩ := hb
  refine ⟨n+m,p * X^m + q * X^n,?_⟩
  rw [map_add,map_mul,map_mul,map_pow,map_pow,aeval_X,← ep,← eq,pow_add]
  ring

theorem Cleared.mul (ha : Cleared R x a) (hb : Cleared R x b) : Cleared R x (a*b) := by
  obtain ⟨n,p,ep⟩ := ha
  obtain ⟨m,q,eq⟩ := hb
  refine ⟨n+m,p*q,?_⟩
  rw [map_mul,← ep,← eq,pow_add]
  ring

theorem Cleared.pow (ha : Cleared R x a) (k : ℕ) : Cleared R x (a^k) := by
  obtain ⟨n,p,e⟩ := ha
  exact ⟨n*k,p^k,by rw [map_pow,← e,mul_pow,pow_mul]⟩

theorem Cleared.base (R : Type) [CommRing R] [Algebra R A] (x : A) (a : R) :
    Cleared R x (algebraMap R A a) :=
  ⟨0,Polynomial.C a,by rw [pow_zero,mul_one,aeval_C]⟩

variable {t : R}

theorem clear_node {x : Windows.NodeAlgebra.Ring t} (hu : Cleared R x (high t))
    (hv : Cleared R x (low t)) (b : Windows.NodeAlgebra.Ring t) : Cleared R x b := by
  have line (p : R[X]) : Cleared R x (embed t p) := by
    induction p using Polynomial.induction_on' with
    | add p q i j => rw [map_add]; exact i.add j
    | monomial n r =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow]
      have eq : embed t X = high t + low t := (add_sub_cancel _ _).symm
      rw [eq]
      exact (Cleared.base R x r).mul ((hu.add hv).pow _)
  obtain ⟨p,q,rfl⟩ := linear t b
  exact (line p).add ((line q).mul hu)

theorem clear_high (b : Windows.NodeAlgebra.Ring t) : Cleared R (high t) b :=
  clear_node ⟨0,X,by rw [pow_zero,mul_one,aeval_X]⟩
    ⟨1,Polynomial.C t,by rw [pow_one,mul_comm,product,aeval_C]⟩ b

theorem clear_low (b : Windows.NodeAlgebra.Ring t) : Cleared R (low t) b :=
  clear_node ⟨1,Polynomial.C t,by rw [pow_one,product,aeval_C]⟩
    ⟨0,X,by rw [pow_zero,mul_one,aeval_X]⟩ b

end Models.Socle

end LeanK6.Divisibility.RootAlgebra.Ratios
end
