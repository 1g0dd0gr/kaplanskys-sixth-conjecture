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

public import LeanK6.ColoredSpheres.RibbonOperators.Generator
public import LeanK6.ColoredSpheres.RibbonOperators.DiskBraid

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 8200
set_option maxRecDepth 5300

namespace Divisibility.InvariantHomology.DiskModel
open Module Coalgebra HopfAlgebra TensorProduct DirectSum
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open scoped TensorProduct

universe u v w
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]
  {I : Type w} [DecidableEq I] (C : I → Label k J) (T : Crossing k J)
local notation "U" => fun p => Label.X (wordOf C p)

variable {A : Type*} [Ring A] [Algebra k A] (f : ∀ i, (C i).X →ₗ[k] A)

def quadratic : Prop := ∀ i j x y,
  f i x * f j y = ∑ l, f j ((C j).act (T.r l) y) * f i ((C i).act (T.l l) x)

def evaluate : ∀ p : List I, U p →ₗ[k] A
  | [] => Algebra.linearMap k A
  | i::p => (LinearMap.mul' k A).comp (TensorProduct.map (f i) (evaluate p))

omit [DecidableEq I] in
theorem evaluate_nil (x : k) : evaluate C f [] x = algebraMap k A x := rfl

omit [DecidableEq I] in
theorem evaluate_cons (i : I) (p : List I) (x : (C i).X) (y : U p) :
    evaluate C f (i::p) (x ⊗ₜ[k] y) = f i x * evaluate C f p y := rfl

omit [DecidableEq I] in
theorem evaluate_descends (hf : quadratic C T f) : descends C T (evaluate C f) := by
  intro p q g h x
  induction h with
  | refl => rfl
  | head i j p =>
    change (C i).X ⊗[k] ((C j).X ⊗[k] U p) at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
    | tmul x y =>
      induction y using TensorProduct.inductionOn with
      | add y z hy hz => rw [tmul_add,map_add,map_add,map_add,hy,hz]
      | tmul y z =>
        rw [front_apply,map_sum,evaluate_cons,evaluate_cons,← mul_assoc,hf,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro t _
        rw [evaluate_cons,evaluate_cons,mul_assoc]
  | @push i p q g _ ih =>
    change (C i).X ⊗[k] U p at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
    | tmul x y => rw [inside_apply,evaluate_cons,evaluate_cons,ih]
  | @inv p q g _ ih => rw [← ih (g.symm x),LinearEquiv.apply_symm_apply]
  | cat _ _ ih ik => rw [LinearEquiv.trans_apply,ik,ih]

omit [DecidableEq I] in
theorem evaluate_join (p q : List I) (x : U p) (y : U q) :
    evaluate C f (p++q) (joinOf C p q (x ⊗ₜ[k] y)) =
      evaluate C f p x * evaluate C f q y := by
  induction p with
  | nil => rw [join_nil, map_smul,evaluate_nil,Algebra.smul_def]; rfl
  | cons i p ih =>
    change (C i).X ⊗[k] U p at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [add_tmul,map_add,map_add,map_add,hx,hy,add_mul]
    | tmul x z => 
      change f i x * evaluate C f (p ++ q) (joinOf C p q (z ⊗ₜ[k] y)) =
        (f i x * evaluate C f p z) * evaluate C f q y
      rw [ih,mul_assoc]

def extend (hf : quadratic C T f) : DiskAlg C T →ₐ[k] A :=
  AlgHom.ofLinearMap (diskLift C T _ (evaluate_descends C T f hf))
    (by change diskLift C T _ _ (single C T [] (1 : k)) = 1
        rw [diskLift_single,evaluate_nil,map_one])
    (by
      intro x y
      induction x using disk_ind C T with
      | zero => simp
      | add x z hx hz => rw [add_mul,map_add,map_add,hx,hz,add_mul]
      | of p x =>
        induction y using disk_ind C T with
        | zero => simp
        | add y z hy hz => rw [mul_add,map_add,map_add,hy,hz,mul_add]
        | of q y => rw [single_mul,diskLift_single,diskLift_single,diskLift_single,evaluate_join])

theorem extend_single (hf : quadratic C T f) (p : List I) (x : U p) :
    extend C T f hf (single C T p x) = evaluate C f p x :=
  diskLift_single C T _ (evaluate_descends C T f hf) p x

theorem extend_atom (hf : quadratic C T f) (i : I) (x : (C i).X) :
    extend C T f hf (atom C T i x) = f i x := by
  rw [atom_apply,extend_single,evaluate_cons,evaluate_nil,map_one,mul_one]

theorem quadratic_atom : quadratic C T (atom C T) := by
  intro i j x y
  rw [disk_braided]
  exact Finset.sum_congr rfl fun l _ => congrArg₂ (· * ·)
    (atom_equiv C T j (T.r l) y).symm (atom_equiv C T i (T.l l) x).symm

end Divisibility.InvariantHomology.DiskModel
end
