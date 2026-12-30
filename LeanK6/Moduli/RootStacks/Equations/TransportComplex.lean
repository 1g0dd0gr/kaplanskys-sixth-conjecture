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

public import LeanK6.Moduli.RootStacks.Equations.Transport
public import LeanK6.Moduli.RootStacks.Equations.Geometric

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
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

open CategoryTheory

namespace Frame
variable {U V : Tree m} [Fact (2 ≤ m)]
namespace Transport
variable {x : Frame T r ℂ} {y : Frame U r ℂ} {z : Frame V r ℂ}

def complex (f : Transport x y) : x.curve ⟶ y.curve where
  eq := Coarse.Common.complex.mp f.base
  scale k := (f.scale k : ℂ)
  ne k := (f.scale k).ne_zero
  linear k := by
    have e := congrArg Units.val (f.linear k)
    rw [Units.val_mul,Units.val_mul,Units.val_pow_eq_pow_val,f.base.weight_complex] at e
    exact e
  sections := f.sections

def ofComplex (f : x.curve ⟶ y.curve) : Transport x y where
  base := Coarse.Common.complex.mpr f.eq
  scale k := Units.mk0 _ (f.ne k)
  linear k := by
    apply Units.ext
    rw [Units.val_mul,Units.val_mul,Units.val_pow_eq_pow_val,Coarse.Common.weight_complex]
    exact f.linear k
  sections := f.sections

def complexEquiv (x : Frame T r ℂ) (y : Frame U r ℂ) :
    Transport x y ≃ (x.curve ⟶ y.curve) where
  toFun := complex
  invFun := ofComplex
  left_inv _ := ext fun _ => Units.ext rfl
  right_inv _ := RootCurve.Arrow.ext fun _ => rfl

theorem complex_id (x : Frame T r ℂ) : (id x).complex = 𝟙 _ :=
  RootCurve.Arrow.ext fun _ => rfl

theorem complex_join (f : Transport x y) (g : Transport y z) :
    (f.join g).complex = f.complex ≫ g.complex :=
  RootCurve.Arrow.ext fun _ => rfl

theorem complex_inverse (f : Transport x y) :
    f.inverse.complex = Groupoid.inv f.complex :=
  RootCurve.Arrow.ext fun _ => Units.val_inv_eq_inv_val _

theorem complex_slice [NeZero r] {x : Slice T r ℂ} {y : Slice U r ℂ} (f : Slice.Arrow x y) :
    (Slice.Arrow.transport _ _ f).complex = f.complex :=
  RootCurve.Arrow.ext fun _ => rfl

end Transport
end Frame

end LeanK6.Divisibility.RootAlgebra
end
