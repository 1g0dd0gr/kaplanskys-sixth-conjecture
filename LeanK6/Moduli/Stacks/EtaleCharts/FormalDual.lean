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

public import LeanK6.Moduli.Stacks.EtaleCharts.Criteria
public import LeanK6.Moduli.Stacks.Properness.IntegralPoints
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.TrivSqZeroExt.Ideal

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 3200

namespace LeanK6.Divisibility.Algebraic

namespace Formal
open MvPolynomial TrivSqZeroExt

abbrev π : DualNumber ℂ →ₐ[ℂ] ℂ := fstHom ℂ ℂ ℂ

theorem surjective : Function.Surjective π := fun c => ⟨(c,0),rfl⟩

theorem nilpotent : IsNilpotent (RingHom.ker π.toRingHom) :=
  ⟨2,kerIdeal_sq ℂ ℂ⟩

variable {I : Type} [Fintype I]

def dual (x v : I → ℂ) : I → DualNumber ℂ := fun i => (x i,v i)

open PolynomialData in
theorem polynomial (p : MvPolynomial I ℂ) (x v : I → ℂ) :
    aeval (dual x v) p = ((value p x,jac p x v) : DualNumber ℂ) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C,jac_C,value,aeval_C]
    rfl
  | add p q hp hq =>
    rw [map_add,hp,hq,jac_add,show value (p + q) x = value p x + value q x from map_add _ _ _]
    rfl
  | mul_X p i hp =>
    rw [map_mul,hp,aeval_X,jac_mul,jac_X]
    apply TrivSqZeroExt.ext
    · change value p x * x i = value (p * X i) x
      rw [value,value,map_mul,aeval_X]
    · change value p x * v i + jac p x v * x i = value p x * v i + value (X i) x * jac p x v
      rw [mul_comm (jac p x v),show value (X i) x = x i from aeval_X x i]

end Formal

namespace Affine
open Formal

variable {X : Affine} (x : X.C) {v : X.I → ℂ}

def jet (hv : v ∈ X.tangent x) : X.Pt (DualNumber ℂ) :=
  ⟨dual x.val v,fun j => by
    rw [polynomial]
    exact TrivSqZeroExt.ext (x.property j) (hv j)⟩

def velocity (p : X.Pt (DualNumber ℂ)) : X.I → ℂ :=
  fun i => (p.val i).snd

theorem jet_base (hv : v ∈ X.tangent x) : push π (jet x hv) = x := rfl

theorem velocity_jet (hv : v ∈ X.tangent x) : velocity (jet x hv) = v := rfl

theorem dual_velocity (p : X.Pt (DualNumber ℂ)) :
    dual (push π p).val (velocity p) = p.val := rfl

theorem velocity_mem (p : X.Pt (DualNumber ℂ)) :
    velocity p ∈ X.tangent (push π p) := by
  intro j
  have e := polynomial (X.eqn j) (push π p).val (velocity p)
  rw [dual_velocity,p.property j] at e
  exact congrArg TrivSqZeroExt.snd e.symm

theorem velocity_mem_of (p : X.Pt (DualNumber ℂ)) (h : push π p = x) :
    velocity p ∈ X.tangent x := h ▸ velocity_mem p

def jetEquiv : ↥(X.tangent x) ≃ {p : X.Pt (DualNumber ℂ) // push π p = x} where
  toFun v := ⟨jet x v.property,jet_base x v.property⟩
  invFun p := ⟨velocity p.val,velocity_mem_of x _ p.property⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨p,rfl⟩
    rfl

end Affine

end LeanK6.Divisibility.Algebraic
end
