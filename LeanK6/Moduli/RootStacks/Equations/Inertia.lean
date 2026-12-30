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

public import LeanK6.Moduli.RootStacks.Equations.Geometric
public import Mathlib.RingTheory.RootsOfUnity.Complex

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

namespace Slice

abbrev ZeroNodes (x : Slice T r ℂ) := {V : T.Node // x.root V = 0}

abbrev Inertia (x : Slice T r ℂ) :=
  (Option (Fin m) → Phase r) × (x.ZeroNodes → Phase r)

def includeInertia (x : Slice T r ℂ) (a : x.Inertia) : Scalars T r ℂ :=
  (a.1,fun V => if h : x.root V = 0 then a.2 ⟨V,h⟩ else 1)

theorem include_fix (x : Slice T r ℂ) (a : x.Inertia) : x.includeInertia a • x = x := by
  refine ext rfl (funext fun V => ?_)
  change ((if h : x.root V = 0 then a.2 ⟨V,h⟩ else (1 : Phase r)).val.val * x.root V) = _
  split
  next h => rw [h,mul_zero]
  next => exact one_mul _

theorem nonzero_fixed (x : Slice T r ℂ) {a : Scalars T r ℂ} (e : a • x = x)
    {V : T.Node} (h : x.root V ≠ 0) : a.2 V = 1 := by
  have k : (a.2 V).val.val * x.root V = x.root V := congrFun (congrArg root e) V
  exact Subtype.ext (Units.ext (mul_right_cancel₀ h (k.trans (one_mul _).symm)))

def fixedPoints (x : Slice T r ℂ) : {a : Scalars T r ℂ // a • x = x} ≃ x.Inertia where
  toFun a := (a.val.1,fun V => a.val.2 V.val)
  invFun b := ⟨x.includeInertia b,x.include_fix b⟩
  left_inv a := by
    refine Subtype.ext (Prod.ext rfl (funext fun V => ?_))
    change (if h : x.root V = 0 then a.val.2 V else 1) = a.val.2 V
    split
    · rfl
    next h => exact (x.nonzero_fixed a.property h).symm
  right_inv a := by
    refine Prod.ext rfl (funext fun V => ?_)
    simp only [includeInertia,dite_eq_left V.property]

variable [Fact (2 ≤ m)] [NeZero r]

def curveQuotient (x y : Slice T r ℂ) :
    (x.frame.curve ⟶ y.frame.curve) ≃ {a : T.Flags r // a • y = x} :=
  (Arrow.complexEquiv x y).symm.trans (Arrow.quotient x y)

def inertia (x : Slice T r ℂ) : (x.frame.curve ⟶ x.frame.curve) ≃ x.Inertia :=
  (curveQuotient x x).trans x.fixedPoints

theorem inertia_order (x : Slice T r ℂ) :
    Nat.card (x.frame.curve ⟶ x.frame.curve) = r ^ (m + 1 + Fintype.card x.ZeroNodes) := by
  rw [Nat.card_congr (inertia x),Nat.card_prod,Nat.card_fun,Nat.card_fun,
    show Nat.card (Phase r) = r from Complex.card_rootsOfUnity r,
    Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_fin,Nat.card_eq_fintype_card,pow_add r (m+1)]

end Slice

end LeanK6.Divisibility.RootAlgebra
end
