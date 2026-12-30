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

public import LeanK6.Moduli.RootStacks.Equations.Overlaps
public import LeanK6.Moduli.RootStacks.Equations.Local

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

namespace Slice

variable {U V : Tree m} [Fact (2 ≤ m)] [NeZero r]

namespace Arrow

variable {x : Slice T r ℂ} {y : Slice U r ℂ} {z : Slice V r ℂ}

def complex (f : Arrow x y) : x.frame.curve ⟶ y.frame.curve where
  eq := Coarse.Common.complex.mp f.base
  scale k := (f.scale k : ℂ)
  ne k := (f.scale k).ne_zero
  linear k := by
    change 1 * (f.scale k : ℂ) ^ r = changeAt Fact.out U T x.base.curve k * 1
    rw [one_mul,mul_one,← f.base.weight_complex Fact.out k,← f.linear]
    rfl
  sections := f.sections

def ofComplex (f : x.frame.curve ⟶ y.frame.curve) : Arrow x y where
  base := Coarse.Common.complex.mpr f.eq
  scale k := Units.mk0 _ (f.ne k)
  linear k := by
    apply Units.ext
    rw [Coarse.Common.weight_complex]
    have e := f.linear k
    change 1 * f.scale k ^ r = changeAt Fact.out U T x.base.curve k * 1 at e
    rw [one_mul,mul_one] at e
    exact e
  sections := f.sections

def complexEquiv (x : Slice T r ℂ) (y : Slice U r ℂ) :
    Arrow x y ≃ (x.frame.curve ⟶ y.frame.curve) where
  toFun := complex
  invFun := ofComplex
  left_inv _ := ext fun _ => Units.ext rfl
  right_inv _ := RootCurve.Arrow.ext fun _ => rfl

theorem complex_id (x : Slice T r ℂ) : (id x).complex = 𝟙 _ :=
  RootCurve.Arrow.ext fun _ => rfl

theorem complex_join (f : Arrow x y) (g : Arrow y z) :
    (f.join g).complex = f.complex ≫ g.complex :=
  RootCurve.Arrow.ext fun _ => rfl

theorem complex_inverse (f : Arrow x y) :
    f.inverse.complex = Groupoid.inv f.complex :=
  RootCurve.Arrow.ext fun _ => Units.val_inv_eq_inv_val _

def same (x y : Slice T r R) : Arrow x y ≃ Frame.Arrow x.frame y.frame where
  toFun f := {
    eq := f.base.eq.trans (x.base.move_self)
    scale := f.scale
    linear k := by
      change 1 * f.scale k ^ r = 1
      rw [one_mul,f.linear]
      exact x.base.link_one Fact.out k
    sections := f.sections }
  invFun g := {
    base := ⟨x.base.meets_self,g.eq.trans x.base.move_self.symm⟩
    scale := g.scale
    linear k := (power g k).trans (x.base.link_one Fact.out k).symm
    sections := g.sections }
  left_inv _ := ext fun _ => rfl
  right_inv _ := Frame.Arrow.ext fun _ => rfl

def quotient (x y : Slice T r R) : Arrow x y ≃ {a : Scalars T r R // a • y = x} :=
  (same x y).trans (quotientArrows x y)

end Arrow

def chartArrows (x : (chart T r).C) (y : (chart U r).C) :
    Arrow (chartPoints T r ℂ x) (chartPoints U r ℂ y) ≃ (interpret T r x ⟶ interpret U r y) :=
  Arrow.complexEquiv _ _

end Slice

end LeanK6.Divisibility.RootAlgebra
end
