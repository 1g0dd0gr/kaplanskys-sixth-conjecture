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

public import LeanK6.Moduli.RootStacks.Equations.Slice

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

open CategoryTheory

namespace Frame

structure Arrow (x y : Frame T r R) where
  eq : y.base = x.base
  scale : Index m → Rˣ
  linear : ∀ k, x.coeff k * scale k ^ r = y.coeff k
  sections : ∀ k, (scale k : R) * y.sectionVal k = x.sectionVal k

namespace Arrow

variable {x y z : Frame T r R}

@[ext] theorem ext {a b : Arrow x y} (h : ∀ k, a.scale k = b.scale k) : a = b := by
  cases a; cases b
  congr
  exact funext h

def identity (x : Frame T r R) : Arrow x x where
  eq := rfl
  scale _ := 1
  linear _ := by rw [one_pow,mul_one]
  sections _ := one_mul _

def join (f : Arrow x y) (g : Arrow y z) : Arrow x z where
  eq := g.eq.trans f.eq
  scale k := f.scale k * g.scale k
  linear k := by rw [mul_pow,← mul_assoc,f.linear,g.linear]
  sections k := by rw [Units.val_mul,mul_assoc,g.sections,f.sections]

def inverse (f : Arrow x y) : Arrow y x where
  eq := f.eq.symm
  scale k := (f.scale k)⁻¹
  linear k := by rw [← f.linear,inv_pow,mul_inv_cancel_right]
  sections k := by rw [← f.sections,← mul_assoc,Units.inv_mul,one_mul]

def push (φ : R →+* S) (f : Arrow x y) : Arrow (x.push φ) (y.push φ) where
  eq := congrArg (Coarse.push φ) f.eq
  scale k := Units.map φ.toMonoidHom (f.scale k)
  linear k := by
    have e := congrArg (Units.map φ.toMonoidHom) (f.linear k)
    rw [map_mul,map_pow] at e
    exact e
  sections k := by
    have e := congrArg φ (f.sections k)
    rw [map_mul] at e
    exact e

end Arrow

instance : Groupoid (Frame T r R) where
  Hom := Arrow
  id := Arrow.identity
  comp := Arrow.join
  inv := Arrow.inverse
  assoc _ _ _ := Arrow.ext fun _ => mul_assoc _ _ _
  id_comp _ := Arrow.ext fun _ => one_mul _
  comp_id _ := Arrow.ext fun _ => mul_one _
  inv_comp _ := Arrow.ext fun _ => inv_mul_cancel _
  comp_inv _ := Arrow.ext fun _ => mul_inv_cancel _

def changeAlong (T : Tree m) (r : ℕ) (φ : R →+* S) : Frame T r R ⥤ Frame T r S where
  obj := push φ
  map := Arrow.push φ
  map_id _ := Arrow.ext fun _ => map_one _
  map_comp _ _ := Arrow.ext fun _ => map_mul _ _ _

end Frame

end LeanK6.Divisibility.RootAlgebra
end
