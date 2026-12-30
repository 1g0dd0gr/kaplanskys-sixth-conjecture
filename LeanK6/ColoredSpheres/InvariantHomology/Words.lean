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
Natural localization map on the absolute two-sided bar resolution.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.TorNat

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

variable (k : Type u) {R B A : Type v} [Field k] [CommRing R] [Algebra k R]
  [Ring B] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
  [Ring A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
  (j : B →ₐ[R] A)
local notation "T" => B ⊗[k] Bᵐᵒᵖ
local notation "L" => A ⊗[k] Aᵐᵒᵖ
local notation "φ" => AlgHom.toRingHom (joint k j)

def biMap {P : Bi.{u,v,v} k B} {Q : Bi.{u,v,v} k A} (F : P.V →ₗ[k] Q.V)
    (left : ∀ a x, F (P.L a x) = Q.L (j a) (F x))
    (right : ∀ a x, F (P.R (MulOpposite.op a) x) = Q.R (MulOpposite.op (j a)) (F x)) :
    P.V →ₛₗ[φ] Q.V where
  toFun := F
  map_add' := map_add _
  map_smul' t x := by
    change F (t • x) = joint k j t • F x
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add,add_smul,ha,hb]
    | tmul a b =>
      rw [show b = MulOpposite.op b.unop from rfl,joint_tmul,Bi.act,Bi.act,left,right]

/-- Localize every entry, including the internal tensor factors. -/
def wordRaw : ∀ i, (term k B i).V →ₗ[k] (term k A i).V
  | 0 => (j.restrictScalars k).toLinearMap
  | i+1 => TensorProduct.map (j.restrictScalars k).toLinearMap (wordRaw i)

theorem wordRaw_tmul (i : ℕ) (a : B) (x : (term k B i).V) :
    wordRaw k j (i+1) (a ⊗ₜ[k] x) = j a ⊗ₜ[k] wordRaw k j i x :=
  TensorProduct.map_tmul (j.restrictScalars k).toLinearMap (wordRaw k j i) _ _

theorem wordRaw_left (i : ℕ) (a : B) (x : (term k B i).V) :
    wordRaw k j i ((term k B i).L a x) = (term k A i).L (j a) (wordRaw k j i x) := by
  cases i with
  | zero => exact map_mul j a x
  | succ i =>
    change B ⊗[k] (term k B i).V at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul b x => rw [term_left,wordRaw_tmul,wordRaw_tmul,term_left,map_mul]

theorem wordRaw_right (i : ℕ) (a : B) (x : (term k B i).V) :
    wordRaw k j i ((term k B i).R (MulOpposite.op a) x) =
      (term k A i).R (MulOpposite.op (j a)) (wordRaw k j i x) := by
  induction i with
  | zero => exact map_mul j x a
  | succ i ih =>
    change B ⊗[k] (term k B i).V at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul b x => rw [term_right,wordRaw_tmul,wordRaw_tmul,term_right,ih]

def wordMap (i : ℕ) : Word k B i →ₛₗ[φ] Word k A i :=
  biMap k j (P:=term k B i) (Q:=term k A i) (wordRaw k j i)
    (wordRaw_left k j i) (wordRaw_right k j i)

theorem word_chain (i : ℕ) (x : Word k B (i+1)) :
    differential k A i (wordMap k j (i+1) x) = wordMap k j i (differential k B i x) := by
  change raw k A i (wordRaw k j (i+1) x) = wordRaw k j i (raw k B i x)
  change (term k B (i+1)).V at x
  induction i with
  | zero =>
    change B ⊗[k] B at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul a b =>
      rw [wordRaw_tmul,raw_zero,raw_zero]
      exact (map_mul j a b).symm
  | succ i ih =>
    change B ⊗[k] (term k B (i+1)).V at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul a x =>
      rw [wordRaw_tmul,raw_succ,raw_succ,map_sub,wordRaw_left,wordRaw_tmul,ih]

variable (S : Submonoid R) [IsLocalizedModule S j.toLinearMap]

theorem aug_bij {X U : Type v}
    [AddCommGroup X] [Module T X] [Module R X] [AddCommGroup U] [Module L U] [Module R U]
    (f : X →ₛₗ[φ] U) (g : X →ₗ[R] U) [IsLocalizedModule S g] (fg : ∀ x, f x = g x)
    (a : ∀ s : S, ∀ x : X, outside k R B (first k S s).val • x = (s:R) • x)
    (a' : ∀ s : S, ∀ y : U, outside k R A (first k S s).val • y = (s:R) • y) :
    Function.Bijective (extend k S j f) := by
  apply extend_bijective
  · intro x hx
    rw [fg,IsLocalizedModule.eq_zero_iff S g] at hx
    obtain ⟨p,hp⟩ := hx
    exact ⟨first k S p,(a p x).trans hp⟩
  · intro y
    obtain ⟨⟨x,p⟩,hp⟩ := IsLocalizedModule.surj S g y
    exact ⟨first k S p,x,(a' p y).trans (hp.trans (fg x).symm)⟩

variable (B) in
theorem word_first (s : S) (x : B) :
    outside k R B (first k S s).val • (show Word k B 0 from x) = (s:R) • x := by
  change outside k R B ((s:R) ⊗ₜ[k] (1:R)) • (show (term k B 0).V from x) = _
  rw [outside,Algebra.TensorProduct.map_tmul,map_one,Bi.act,map_one,Algebra.smul_def]
  rfl

theorem word_aug :
    Function.Bijective (extend k S j (wordMap k j 0)) := by
  let : Module R (Word k B 0) := inferInstanceAs (Module R B)
  let : Module R (Word k A 0) := inferInstanceAs (Module R A)
  let g : Word k B 0 →ₗ[R] Word k A 0 := j.toLinearMap
  let : IsLocalizedModule S g := inferInstanceAs (IsLocalizedModule S j.toLinearMap)
  exact aug_bij k j S (wordMap k j 0) g (fun x => rfl) (word_first k B S) (word_first k A S)

end Divisibility.InvariantHomology.Outside
