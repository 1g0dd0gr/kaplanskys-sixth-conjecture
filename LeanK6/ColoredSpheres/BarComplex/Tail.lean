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

public import LeanK6.ColoredSpheres.BarComplex.Free

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
# The end of the two-sided bar complex

Tail n is R to tensor power n with one B appended on the right, all tensor products
being over the ground field k. The map ins is the insertion of the central algebra R
into B.
-/
noncomputable section
open Module TensorProduct
namespace LeanK6.ColoredSpheres.Bar
universe u v

structure Strip (k : Type u) (R B : Type v) [Field k] [CommRing R] [Ring B]
    [Algebra k R] [Algebra k B] where
  V : Type v
  [add : AddCommGroup V]
  [mod : Module k V]
  L : R →ₐ[k] Module.End k V
  Rg : Bᵐᵒᵖ →ₐ[k] Module.End k V
  comm : ∀ a b, Commute (L a) (Rg b)

attribute [instance] Strip.add Strip.mod

variable {k : Type u} {R B : Type v} [Field k] [CommRing R] [Ring B]
  [Algebra k R] [Algebra k B] [Algebra R B] [IsScalarTower k R B]

omit [Algebra R B] [IsScalarTower k R B] in
theorem Strip.swap (X : Strip k R B) (a : R) (b : Bᵐᵒᵖ) (x : X.V) :
    X.L a (X.Rg b x) = X.Rg b (X.L a x) := LinearMap.congr_fun (X.comm a b).eq x

variable (k R B) in
abbrev tailZero : Strip k R B where
  V := B
  L := (regular k B).L.comp (IsScalarTower.toAlgHom k R B)
  Rg := (regular k B).R
  comm := fun a b => (regular k B).comm (algebraMap R B a) b

abbrev cons (X : Strip k R B) : Strip k R B where
  V := R ⊗[k] X.V
  L := (Module.End.rTensorAlgHom k R X.V).comp (Algebra.lmul k R)
  Rg := (Module.End.lTensorAlgHom k X.V R).comp X.Rg
  comm := by
    intro a b
    change _ * _ = _ * _
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      change ((Algebra.lmul k R a).rTensor X.V) ((X.Rg b).lTensor R (x ⊗ₜ[k] y)) =
        (X.Rg b).lTensor R ((Algebra.lmul k R a).rTensor X.V (x ⊗ₜ[k] y))
      rw [LinearMap.lTensor_tmul,LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,
        LinearMap.lTensor_tmul]
    | add x y hx hy => rw [map_add,map_add,hx,hy]

variable (k R B) in
abbrev tail : ℕ → Strip k R B := Nat.rec (tailZero k R B) (fun _ X => cons X)

theorem tail_left (n : ℕ) (a c : R) (x : (tail k R B n).V) :
    (tail k R B (n+1)).L a (c ⊗ₜ[k] x) = (a*c) ⊗ₜ[k] x :=
  LinearMap.rTensor_tmul _ (Algebra.lmul k R a) _ _

theorem tail_right (n : ℕ) (b : Bᵐᵒᵖ) (c : R) (x : (tail k R B n).V) :
    (tail k R B (n+1)).Rg b (c ⊗ₜ[k] x) = c ⊗ₜ[k] (tail k R B n).Rg b x :=
  LinearMap.lTensor_tmul _ ((tail k R B n).Rg b) _ _

variable (k R B) in
def tailD : ∀ n, (tail k R B (n+1)).V →ₗ[k] (tail k R B n).V
  | 0 => TensorProduct.lift (tail k R B 0).L.toLinearMap
  | n+1 => TensorProduct.lift (tail k R B (n+1)).L.toLinearMap - (tailD n).lTensor R

theorem tailD_zero (r : R) (b : B) : tailD k R B 0 (r ⊗ₜ[k] b) = r • b := by
  change TensorProduct.lift (tail k R B 0).L.toLinearMap (r ⊗ₜ[k] b) = _
  rw [TensorProduct.lift.tmul,Algebra.smul_def]
  rfl

theorem tailD_succ (n : ℕ) (a : R) (x : (tail k R B (n+1)).V) :
    tailD k R B (n+1) (a ⊗ₜ[k] x) =
      (tail k R B (n+1)).L a x - a ⊗ₜ[k] tailD k R B n x := by
  change TensorProduct.lift (tail k R B (n+1)).L.toLinearMap (a ⊗ₜ[k] x) -
    (tailD k R B n).lTensor R (a ⊗ₜ[k] x) = _
  rw [TensorProduct.lift.tmul,LinearMap.lTensor_tmul]
  rfl

theorem tailD_left (n : ℕ) (a : R) (x : (tail k R B (n+1)).V) :
    tailD k R B n ((tail k R B (n+1)).L a x) =
    (tail k R B n).L a (tailD k R B n x) := by
  change R ⊗[k] (tail k R B n).V at x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul b y =>
    rw [tail_left]
    cases n with
    | zero =>
      rw [tailD_zero,tailD_zero,mul_smul]
      change _ = algebraMap R B a * (b • (y : B))
      rw [Algebra.smul_def]
    | succ m => rw [tailD_succ,tailD_succ,map_sub,tail_left,map_mul,mul_apply_eq_comp]

theorem tailD_right (n : ℕ) (b : Bᵐᵒᵖ) (x : (tail k R B (n+1)).V) :
    tailD k R B n ((tail k R B (n+1)).Rg b x) =
    (tail k R B n).Rg b (tailD k R B n x) := by
  induction n with
  | zero =>
    change R ⊗[k] B at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul a c =>
      rw [tail_right,tailD_zero,tailD_zero]
      exact (Algebra.smul_mul_assoc a c b.unop).symm
  | succ m ih =>
    change R ⊗[k] (tail k R B (m+1)).V at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul a y => rw [tail_right,tailD_succ,tailD_succ,map_sub,tail_right,ih,Strip.swap]

theorem tailD_zero₂ (n : ℕ) (x : (tail k R B (n+2)).V) :
    tailD k R B n (tailD k R B (n+1) x) = 0 := by
  induction n with
  | zero =>
    change R ⊗[k] (tail k R B 1).V at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
    | tmul a x =>
      rw [tailD_succ,map_sub,tailD_left,tailD_zero,Algebra.smul_def]
      exact sub_self _
  | succ n ih =>
    change R ⊗[k] (tail k R B (n+2)).V at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
    | tmul a x => rw [tailD_succ,map_sub,tailD_left,tailD_succ,ih,tmul_zero,sub_zero,sub_self]


variable (k R B) in
def ins : ∀ n, (tail k R B n).V →ₗ[k] (term k B n).V
  | 0 => LinearMap.id
  | n+1 => TensorProduct.map (IsScalarTower.toAlgHom k R B).toLinearMap (ins n)

theorem ins_tmul (n : ℕ) (r : R) (x : (tail k R B n).V) :
    ins k R B (n+1) (r ⊗ₜ[k] x) = algebraMap R B r ⊗ₜ[k] ins k R B n x :=
  TensorProduct.map_tmul (IsScalarTower.toAlgHom k R B).toLinearMap (ins k R B n) _ _

theorem ins_left (n : ℕ) (r : R) (x : (tail k R B n).V) :
    ins k R B n ((tail k R B n).L r x) = (term k B n).L (algebraMap R B r) (ins k R B n x) := by
  cases n with
  | zero => rfl
  | succ n =>
    change R ⊗[k] (tail k R B n).V at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul a z => rw [tail_left,ins_tmul,ins_tmul,term_left,map_mul]

theorem ins_right (n : ℕ) (b : Bᵐᵒᵖ) (x : (tail k R B n).V) :
    ins k R B n ((tail k R B n).Rg b x) = (term k B n).R b (ins k R B n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change R ⊗[k] (tail k R B n).V at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul a z => rw [tail_right,ins_tmul,ins_tmul,term_right,ih]

theorem ins_comm (n : ℕ) (x : (tail k R B (n+1)).V) :
    raw k B n (ins k R B (n+1) x) = ins k R B n (tailD k R B n x) := by
  induction n with
  | zero =>
    change R ⊗[k] B at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul r b =>
      rw [ins_tmul,raw_zero,tailD_zero,Algebra.smul_def]
      rfl
  | succ n ih =>
    change R ⊗[k] (tail k R B (n+1)).V at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul r y => rw [ins_tmul,raw_succ,tailD_succ,map_sub,ins_tmul,ins_left,ih]

end LeanK6.ColoredSpheres.Bar

