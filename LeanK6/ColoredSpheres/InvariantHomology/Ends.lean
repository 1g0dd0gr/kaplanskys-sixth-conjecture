/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
/-
Changing the outer factors by linear maps over the central ring.
This identifies the extended bar complex with the relative complex.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.Flat

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace Divisibility.InvariantHomology.Outside
open Module LinearMap TensorProduct
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Bar
open scoped LeanK6.ColoredSpheres.Bar
universe u v

variable (k : Type u) {R B : Type v} [Field k] [CommRing R] [Algebra k R]
  [Ring B] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
local notation "T" => B ⊗[k] Bᵐᵒᵖ
local notation "C" => R ⊗[k] R

attribute [local instance low] envModule wordModule
variable {A E : Type v} [Ring A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
  [Ring E] [Algebra k E] [Algebra R E] [IsScalarTower k R E]

def lastSlot (g : B →ₗ[R] A) : ∀ n, (tail k R B n).V →ₗ[k] (tail k R A n).V
  | 0 => g.restrictScalars k
  | n+1 => (lastSlot g n).lTensor R

theorem last_tmul (g : B →ₗ[R] A) (n : ℕ) (r : R) (x : (tail k R B n).V) :
    lastSlot k g (n+1) (r ⊗ₜ[k] x) = r ⊗ₜ[k] lastSlot k g n x :=
  LinearMap.lTensor_tmul _ _ _ _

theorem last_right (g : B →ₗ[R] A) (n : ℕ) (a : A) (x : (tail k R B n).V) :
    (tail k R A n).Rg (MulOpposite.op a) (lastSlot k g n x) =
      lastSlot k ((mulRight R a).comp g) n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change R ⊗[k] (tail k R B n).V at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul r x => rw [last_tmul,tail_right,last_tmul,ih]

theorem last_d (g : B →ₗ[R] A) (n : ℕ) (x : (tail k R B (n+1)).V) :
    tailD k R A n (lastSlot k g (n+1) x) = lastSlot k g n (tailD k R B n x) := by
  induction n with
  | zero =>
    change R ⊗[k] B at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul r b => rw [last_tmul,tailD_zero,tailD_zero]; exact (map_smul g _ _).symm
  | succ n ih =>
    change R ⊗[k] (tail k R B (n+1)).V at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul r x =>
      rw [last_tmul,tailD_succ,tailD_succ,map_sub,last_tmul,ih]
      congr 1
      change R ⊗[k] (tail k R B n).V at x
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add,hx,hy]
      | tmul s y => rw [tail_left,last_tmul,last_tmul,tail_left]

def endsK (f g : B →ₗ[R] A) : ∀ n, (rel k R B n).V →ₗ[k] (rel k R A n).V
  | 0 => (TensorProduct.map f g).restrictScalars k
  | n+1 => TensorProduct.map (f.restrictScalars k) (lastSlot k g n)

theorem ends_zero (f g : B →ₗ[R] A) (a b : B) :
    endsK k f g 0 (a ⊗ₜ[R] b) = f a ⊗ₜ[R] g b := TensorProduct.map_tmul f g a b

theorem ends_tmul (f g : B →ₗ[R] A) (n : ℕ) (b : B) (x : (tail k R B n).V) :
    endsK k f g (n+1) (b ⊗ₜ[k] x) = f b ⊗ₜ[k] lastSlot k g n x :=
  TensorProduct.map_tmul (f.restrictScalars k) (lastSlot k g n) _ _

theorem ends_action (f g : B →ₗ[R] A) (n : ℕ) (a b : A) (x : (rel k R B n).V) :
    (a ⊗ₜ[k] MulOpposite.op b) • endsK k f g n x =
    endsK k ((mulLeft R a).comp f) ((mulRight R b).comp g) n x := by
  rw [Bi.act]
  cases n with
  | zero =>
    change B ⊗[R] B at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul c d =>
      rw [ends_zero,ends_zero]
      change (mulLeft R a).rTensor A ((mulRight R b).lTensor A (f c ⊗ₜ[R] g d)) = _
      rw [lTensor_tmul,rTensor_tmul,comp_apply,comp_apply]
  | succ n =>
    change B ⊗[k] (tail k R B n).V at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul c x => rw [ends_tmul,rel_right,rel_left,last_right,ends_tmul,comp_apply,mulLeft_apply]

theorem last_comp (g : B →ₗ[R] A) (h : A →ₗ[R] E) (n : ℕ) (x : (tail k R B n).V) :
    lastSlot k h n (lastSlot k g n x) = lastSlot k (h.comp g) n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change R ⊗[k] (tail k R B n).V at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul r x => rw [last_tmul,last_tmul,last_tmul,ih]

theorem ends_comp (f g : B →ₗ[R] A) (h i : A →ₗ[R] E) (n : ℕ) (x : (rel k R B n).V) :
    endsK k h i n (endsK k f g n x) = endsK k (h.comp f) (i.comp g) n x := by
  cases n with
  | zero =>
    change B ⊗[R] B at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul a b => rw [ends_zero,ends_zero,ends_zero,comp_apply,comp_apply]
  | succ n =>
    change B ⊗[k] (tail k R B n).V at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul b x => rw [ends_tmul,ends_tmul,ends_tmul,last_comp,comp_apply]

variable (R B) in
theorem ends_id (n : ℕ) (x : (rel k R B n).V) :
    endsK k (LinearMap.id : B →ₗ[R] B) LinearMap.id n x = x := by
  have h (m : ℕ) (z : (tail k R B m).V) : lastSlot k (LinearMap.id : B →ₗ[R] B) m z = z := by
    induction m with
    | zero => rfl
    | succ m ih =>
      change R ⊗[k] (tail k R B m).V at z
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add,hx,hy]
      | tmul r x => rw [last_tmul,ih]
  cases n with
  | zero =>
    change B ⊗[R] B at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,hx,hy]
    | tmul a b => rw [ends_zero,id_apply,id_apply]
  | succ n =>
    change B ⊗[k] (tail k R B n).V at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,hx,hy]
    | tmul b x => rw [ends_tmul,id_apply,h]

theorem ends_central (f g : B →ₗ[R] A) (n : ℕ) (r : C) (x : (rel k R B n).V) :
    endsK k f g n (outside k R B r • x) = outside k R A r • endsK k f g n x := by
  induction r using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,add_smul,hx,hy]
  | tmul r s =>
    unfold outside
    rw [Algebra.TensorProduct.map_tmul,Algebra.TensorProduct.map_tmul]
    change endsK k f g n ((algebraMap R B r ⊗ₜ[k] MulOpposite.op (algebraMap R B s)) • x) =
      (algebraMap R A r ⊗ₜ[k] MulOpposite.op (algebraMap R A s)) • _
    have hl : f.comp (mulLeft R (algebraMap R B r)) = (mulLeft R (algebraMap R A r)).comp f :=
      LinearMap.ext fun x => by simp only [comp_apply,mulLeft_apply,← Algebra.smul_def,map_smul]
    have hr : g.comp (mulRight R (algebraMap R B s)) = (mulRight R (algebraMap R A s)).comp g :=
      LinearMap.ext fun x => by
        simp only [comp_apply,mulRight_apply,← Algebra.commutes,← Algebra.smul_def,map_smul]
    rw [ends_action]
    conv_lhs => rw [← ends_id k R B n x]
    rw [ends_action,LinearMap.comp_id,LinearMap.comp_id,ends_comp,hl,hr]

def endsC (f g : B →ₗ[R] A) (n : ℕ) : RelWord k R B n →ₗ[C] RelWord k R A n where
  toFun := endsK k f g n
  map_add' := map_add (endsK k f g n)
  map_smul' := ends_central k f g n

theorem ends_d (f g : B →ₗ[R] A) (n : ℕ) (x : RelWord k R B (n+1)) :
    centralD k R A n (endsC k f g (n+1) x) = endsC k f g n (centralD k R B n x) := by
  change relRaw k R A n (endsK k f g (n+1) x) = endsK k f g n (relRaw k R B n x)
  change B ⊗[k] (tail k R B n).V at x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a x =>
    rw [ends_tmul]
    cases n with
    | zero =>
      rw [relRaw_zero,relRaw_zero,ends_zero]
      rfl
    | succ n =>
      change R ⊗[k] (tail k R B n).V at x
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy]
      | tmul r x =>
        rw [last_tmul,relRaw_succ,relRaw_succ,map_sub,ends_tmul,ends_tmul,
          ← last_tmul,last_d,map_smul]

end Divisibility.InvariantHomology.Outside
