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
public import LeanK6.Moduli.Stacks.Presentations.Product
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanK6.Divisibility.Algebraic
open Set Filter Topology
open scoped ContDiff

namespace PolynomialData
open MvPolynomial

variable {I J : Type} (u : I → J) (p : MvPolynomial I ℂ)

theorem value_rename (x : J → ℂ) :
    value (rename u p) x = value p (x ∘ u) :=
  aeval_rename u x p

variable [Fintype I] [Fintype J]

theorem jac_rename (x v : J → ℂ) :
    jac (rename u p) x v = jac p (x ∘ u) (v ∘ u) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [rename_C,jac_C,jac_C]
  | add p q h k => rw [map_add,jac_add,h,k,jac_add]
  | mul_X p i h =>
    rw [map_mul,jac_mul,jac_mul p (X i),h,value_rename,value_rename,rename_X,jac_X,jac_X]
    rfl

end PolynomialData

variable {X Y : Affine} {n m : ℕ} {z : (X.prod Y).C}

namespace Equations

open MvPolynomial PolynomialData
variable (a : Equations X (Affine.left z)) (b : Equations Y (Affine.right z))

def prodDen : MvPolynomial (X.I ⊕ Y.I) ℂ :=
  rename Sum.inl a.den * rename Sum.inr b.den

def prodCoeff : X.J ⊕ Y.J → a.K ⊕ b.K → MvPolynomial (X.I ⊕ Y.I) ℂ
  | .inl j, .inl i => rename Sum.inr b.den * rename Sum.inl (a.coeff j i)
  | .inr j, .inr i => rename Sum.inl a.den * rename Sum.inr (b.coeff j i)
  | _, _ => 0

def prod : Equations (X.prod Y) z where
  K := a.K ⊕ b.K
  row := Sum.map a.row b.row
  den := prodDen a b
  nonzero := by
    rw [prodDen,value,map_mul,aeval_rename,aeval_rename]
    exact mul_ne_zero a.nonzero b.nonzero
  coeff := prodCoeff a b
  factor := by
    intro j
    cases j with
    | inl j =>
      change (rename Sum.inl a.den * rename Sum.inr b.den) * rename Sum.inl (X.eqn j) = _
      rw [mul_comm (rename Sum.inl a.den),mul_assoc,← map_mul,a.factor,map_sum,
        Finset.mul_sum,Fintype.sum_sum_type]
      simp only [prodCoeff,Sum.map_inl,Sum.map_inr,zero_mul,Finset.sum_const_zero,
        add_zero,map_mul,mul_assoc]
      rfl
    | inr j =>
      change (rename Sum.inl a.den * rename Sum.inr b.den) * rename Sum.inr (Y.eqn j) = _
      rw [mul_assoc,← map_mul,b.factor,map_sum,Finset.mul_sum,Fintype.sum_sum_type]
      simp only [prodCoeff,Sum.map_inl,Sum.map_inr,zero_mul,Finset.sum_const_zero,
        zero_add,map_mul,mul_assoc]
      rfl

theorem prod_jac_left (v : X.I ⊕ Y.I → ℂ) (k : a.K) :
    (prod a b).jacobian v (Sum.inl k) = a.jacobian (v ∘ Sum.inl) k :=
  jac_rename Sum.inl (X.eqn (a.row k)) z.val v

theorem prod_jac_right (v : X.I ⊕ Y.I → ℂ) (k : b.K) :
    (prod a b).jacobian v (Sum.inr k) = b.jacobian (v ∘ Sum.inr) k :=
  jac_rename Sum.inr (Y.eqn (b.row k)) z.val v

end Equations

end LeanK6.Divisibility.Algebraic
end
