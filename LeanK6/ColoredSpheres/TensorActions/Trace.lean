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

public import LeanK6.ColoredSpheres.TensorActions.Tower
public import LeanK6.Algebra.Antipode.Integral
public import LeanK6.Algebra.Double.Radical
public import Mathlib.LinearAlgebra.Trace

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedVariables false

/-! §4.1. The partial trace over the last factor of a tensor power of a
Hopf algebra with involutive antipode. The regular trace is invariant, so
the partial trace is compatible with the doubling of the strands, and it
preserves the elements which commute with the diagonal elements. -/
noncomputable section
open TensorProduct Coalgebra
namespace LeanK6.PeriodMaps.Tensor
universe u
variable {k : Type u} [Field k] {D : Type u} [Ring D] [HopfAlgebra k D] [Module.Finite k D]

/-- A trace on a Hopf algebra with the invariance of the regular trace. -/
structure InvariantIntegral (l : D →ₗ[k] k) : Prop where
  one : l 1 = 1
  comm : ∀ x y : D, l (x*y) = l (y*x)
  move : ∀ x : D, (TensorProduct.rid k D) (l.lTensor D (comul (R:=k) x)) = l x • (1:D)

variable (l : D →ₗ[k] k)

/-- The partial trace over the last factor. -/
def last : ∀ m, Pow k D (m+1) →ₗ[k] Pow k D m
  | 0 => TensorProduct.lift ((LinearMap.lsmul k k).comp l)
  | m+1 => (last m).lTensor D

theorem last_zero (d : D) (x : k) : last l 0 (cons d (x : Pow k D 0)) = l d*x := rfl

theorem last_cons {m : ℕ} (d : D) (b : Pow k D (m+1)) :
    last l (m+1) (cons d b) = cons d (last l m b) := rfl

/-- The trace over all factors. -/
def full : ∀ m, Pow k D m →ₗ[k] k
  | 0 => LinearMap.id
  | m+1 => TensorProduct.lift ((LinearMap.lsmul k k).comp l |>.compr₂ (LinearMap.id) |>.compl₂ (full m))

theorem full_cons {m : ℕ} (d : D) (b : Pow k D m) : full l (m+1) (cons d b) = l d*full l m b := rfl

theorem last_full (m : ℕ) (x : Pow k D (m+1)) : full l m (last l m x) = full l (m+1) x := by
  induction m with
  | zero =>
    induction x using cons_induction with
    | tmul d b => rfl
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
  | succ m ih =>
    induction x using cons_induction with
    | tmul d b => rw [last_cons,full_cons,full_cons,ih]
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]

theorem last_right {m : ℕ} (x : Pow k D (m+1)) :
    last l (m+1) (right (m+1) x) = right m (last l m x) := rfl

variable {l} (hl : InvariantIntegral l)
include hl

theorem last_left {m : ℕ} (x : Pow k D m) : last l m (left m x) = x := by
  induction m with
  | zero =>
    change last l 0 (cons (algebraMap k D x) 1) = x
    change l (algebraMap k D x)*(1:k) = x
    rw [Algebra.algebraMap_eq_smul_one,map_smul,hl.one,mul_one,smul_eq_mul,mul_one]
  | succ m ih =>
    induction x using cons_induction with
    | tmul d b => rw [left_cons,last_cons,ih]
    | add x y hx hy => rw [map_add,map_add,hx,hy]

omit hl in
theorem last_double {m c : ℕ} (hc : c < m) (x : Pow k D (m+1)) :
    last l (m+1) (double (m+1) c x) = double m c (last l m x) := by
  induction m generalizing c with
  | zero => exact absurd hc (Nat.not_lt_zero c)
  | succ m ih =>
    induction x using cons_induction with
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
    | tmul d b =>
      cases c with
      | zero =>
        change last l (m+1+1) (split (m+1) (cons d b)) = split m (cons d (last l m b))
        rw [split_cons d b (ℛ k d),split_cons d _ (ℛ k d),map_sum]
        rfl
      | succ c =>
        change cons d (last l (m+1) (double (m+1) c b)) = cons d (double m c (last l m b))
        rw [ih (Nat.lt_of_succ_lt_succ hc)]

theorem last_top {m : ℕ} (x : Pow k D (m+1)) :
    last l (m+1) (double (m+1) m x) = left m (last l m x) := by
  induction m with
  | zero =>
    induction x using cons_induction with
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
    | tmul d b =>
      change k at b
      change last l 1 (split 0 (cons d (b : Pow k D 0))) = algebraMap k (Pow k D 1) (l d*b)
      have := congrArg (fun x => b • (first 0 x : Pow k D 1)) (hl.move d)
      rw [← (ℛ k d).eq,map_sum,map_sum,map_sum,Finset.smul_sum,map_smul,map_one] at this
      rw [split_cons d _ (ℛ k d),map_sum,Algebra.algebraMap_eq_smul_one,mul_comm,mul_smul,← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.lTensor_tmul,TensorProduct.rid_tmul,map_smul,smul_smul]
      change ((ℛ k d).left i) ⊗ₜ[k] (l ((ℛ k d).right i)*b) =
        (b*l ((ℛ k d).right i)) • (((ℛ k d).left i) ⊗ₜ[k] (1:k))
      rw [← TensorProduct.tmul_smul,smul_eq_mul,mul_one,mul_comm]
  | succ m ih =>
    induction x using cons_induction with
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
    | tmul d b =>
      change cons d (last l (m+1) (double (m+1) m b)) = cons d (left m (last l m b))
      rw [ih]

omit hl

/-- The last factor. -/
def tail : ∀ m, D →ₐ[k] Pow k D (m+1)
  | 0 => first 0
  | m+1 => (right (m+1)).comp (tail m)

theorem tail_succ (m : ℕ) (d : D) : (tail (m+1) d : Pow k D (m+1+1)) = cons 1 (tail m d) := rfl

theorem left_tail {m : ℕ} (x : Pow k D m) (d : D) : Commute (left m x) (tail m d) := by
  induction m with
  | zero => exact Algebra.commutes (A := Pow k D 1) (show k from x) _
  | succ m ih =>
    induction x using cons_induction with
    | tmul a b =>
      change cons a (left m b)*cons 1 (tail m d) = cons 1 (tail m d)*cons a (left m b)
      rw [cons_mul,cons_mul,mul_one,one_mul,(ih b).eq]
    | add x y hx hy => rw [map_add]; exact hx.add_left hy

theorem last_mul {m : ℕ} (g : Pow k D m) (x : Pow k D (m+1)) :
    last l m (left m g*x) = g*last l m x := by
  induction m with
  | zero =>
    change k at g
    change last l 0 (algebraMap k (Pow k D 1) g*x) = (g*(show k from last l 0 x) : k)
    rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,map_smul]
    rfl
  | succ m ih =>
    induction x using cons_induction with
    | add x y hx hy => rw [mul_add,map_add,map_add,mul_add,hx,hy]
    | tmul d b =>
      induction g using cons_induction with
      | add x y hx hy => rw [map_add,add_mul,map_add,add_mul,hx,hy]
      | tmul a g =>
        rw [left_cons,cons_mul,last_cons,last_cons,cons_mul,ih]

theorem last_mul_right {m : ℕ} (g : Pow k D m) (x : Pow k D (m+1)) :
    last l m (x*left m g) = last l m x*g := by
  induction m with
  | zero =>
    change k at g
    change last l 0 (x*algebraMap k (Pow k D 1) g) = ((show k from last l 0 x)*g : k)
    rw [← Algebra.commutes,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,map_smul]
    exact mul_comm g (show k from last l 0 x)
  | succ m ih =>
    induction x using cons_induction with
    | add x y hx hy => rw [add_mul,map_add,map_add,add_mul,hx,hy]
    | tmul d b =>
      induction g using cons_induction with
      | add x y hx hy => rw [map_add,mul_add,map_add,mul_add,hx,hy]
      | tmul a g =>
        rw [left_cons,cons_mul,last_cons,last_cons,cons_mul,ih]

include hl in
theorem last_tail {m : ℕ} (d : D) (x : Pow k D (m+1)) :
    last l m (tail m d*x) = last l m (x*tail m d) := by
  induction m with
  | zero =>
    induction x using cons_induction with
    | add x y hx hy => rw [mul_add,add_mul,map_add,map_add,hx,hy]
    | tmul a b =>
      change last l 0 (cons d 1*cons a b) = last l 0 (cons a b*cons d 1)
      rw [cons_mul,cons_mul,one_mul,mul_one]
      change l (d*a)*(show k from b) = l (a*d)*(show k from b)
      rw [hl.comm]
  | succ m ih =>
    induction x using cons_induction with
    | add x y hx hy => rw [mul_add,add_mul,map_add,map_add,hx,hy]
    | tmul a b =>
      rw [tail_succ,cons_mul,cons_mul,last_cons,last_cons,one_mul,mul_one,ih]

include hl in
theorem full_comm {m : ℕ} (x y : Pow k D m) : full l m (x*y) = full l m (y*x) := by
  induction m with
  | zero => exact mul_comm (show k from x) y
  | succ m ih =>
    induction x using cons_induction with
    | add x z hx hz => rw [add_mul,mul_add,map_add,map_add,hx,hz]
    | tmul a b =>
      induction y using cons_induction with
      | add x y hx hy => rw [mul_add,add_mul,map_add,map_add,hx,hy]
      | tmul c d => rw [cons_mul,cons_mul,full_cons,full_cons,hl.comm,ih]

end LeanK6.PeriodMaps.Tensor
end
