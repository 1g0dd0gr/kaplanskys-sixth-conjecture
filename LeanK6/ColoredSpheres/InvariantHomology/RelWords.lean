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
Central insertion and passage to local bars form a commuting square,
already on the level of the resolutions. Both sets of inner factors change.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.Words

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

variable (D : Type v) [CommRing D] [Algebra k D] [Algebra R D] [Algebra D A]
  [IsScalarTower k R D] [IsScalarTower k D A] [IsScalarTower R D A]

def stripMap : ∀ i, (tail k R B i).V →ₗ[k] (tail k D A i).V
  | 0 => (j.restrictScalars k).toLinearMap
  | i+1 => TensorProduct.map (IsScalarTower.toAlgHom k R D).toLinearMap (stripMap i)

omit [IsScalarTower R D A] in
theorem strip_tmul (i : ℕ) (r : R) (x : (tail k R B i).V) :
    stripMap k j D (i+1) (r ⊗ₜ[k] x) = algebraMap R D r ⊗ₜ[k] stripMap k j D i x :=
  TensorProduct.map_tmul (IsScalarTower.toAlgHom k R D).toLinearMap (stripMap k j D i) _ _

omit [IsScalarTower R D A] in
theorem strip_right (i : ℕ) (a : B) (x : (tail k R B i).V) :
    stripMap k j D i ((tail k R B i).Rg (MulOpposite.op a) x) =
    (tail k D A i).Rg (MulOpposite.op (j a)) (stripMap k j D i x) := by
  induction i with
  | zero => exact map_mul j x a
  | succ i ih =>
    change R ⊗[k] (tail k R B i).V at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul r x => rw [tail_right,strip_tmul,strip_tmul,tail_right,ih]

theorem strip_d (i : ℕ) (x : (tail k R B (i+1)).V) :
    tailD k D A i (stripMap k j D (i+1) x) = stripMap k j D i (tailD k R B i x) := by
  induction i with
  | zero =>
    change R ⊗[k] B at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul r b =>
      rw [strip_tmul,tailD_zero,tailD_zero]
      change algebraMap R D r • j b = j (r • b)
      rw [map_smul,IsScalarTower.algebraMap_smul]
  | succ i ih =>
    change R ⊗[k] (tail k R B (i+1)).V at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul r x =>
      rw [strip_tmul,tailD_succ,tailD_succ,map_sub,strip_tmul,ih]
      congr 1
      change R ⊗[k] (tail k R B i).V at x
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add,hx,hy]
      | tmul s y => rw [tail_left,strip_tmul,strip_tmul,tail_left,map_mul]

theorem strip_insert (i : ℕ) (x : (tail k R B i).V) :
    wordRaw k j i (ins k R B i x) = ins k D A i (stripMap k j D i x) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change R ⊗[k] (tail k R B i).V at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul r x => rw [ins_tmul,wordRaw_tmul,strip_tmul,ins_tmul,ih,
        AlgHom.commutes,IsScalarTower.algebraMap_apply R D A]

variable (q : B ⊗[R] B →ₗ[R] A ⊗[D] A)
  (hq : ∀ a b : B, q (a ⊗ₜ[R] b) = j a ⊗ₜ[D] j b)

def relMapRaw : ∀ i, (rel k R B i).V →ₗ[k] (rel k D A i).V
  | 0 => q.restrictScalars k
  | i+1 => TensorProduct.map (j.restrictScalars k).toLinearMap (stripMap k j D i)

theorem relMap_tmul (i : ℕ) (b : B) (x : (tail k R B i).V) :
    relMapRaw k j D q (i+1) (b ⊗ₜ[k] x) = j b ⊗ₜ[k] stripMap k j D i x :=
  TensorProduct.map_tmul (j.restrictScalars k).toLinearMap (stripMap k j D i) _ _

include hq in
theorem relMap_left (i : ℕ) (a : B) (x : (rel k R B i).V) :
    relMapRaw k j D q i ((rel k R B i).L a x) =
      (rel k D A i).L (j a) (relMapRaw k j D q i x) := by
  cases i with
  | zero =>
    change B ⊗[R] B at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul b c =>
      change q ((mulLeft R a).rTensor B (b ⊗ₜ[R] c)) =
        (mulLeft D (j a)).rTensor A (q (b ⊗ₜ[R] c))
      rw [rTensor_tmul,mulLeft_apply,hq,hq,rTensor_tmul,mulLeft_apply,map_mul]
  | succ i =>
    change B ⊗[k] (tail k R B i).V at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul b x => rw [rel_left,relMap_tmul,relMap_tmul,rel_left,map_mul]

include hq in
theorem relMap_right (i : ℕ) (a : B) (x : (rel k R B i).V) :
    relMapRaw k j D q i ((rel k R B i).R (MulOpposite.op a) x) =
      (rel k D A i).R (MulOpposite.op (j a)) (relMapRaw k j D q i x) := by
  cases i with
  | zero =>
    change B ⊗[R] B at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul b c =>
      change q ((mulRight R a).lTensor B (b ⊗ₜ[R] c)) =
        (mulRight D (j a)).lTensor A (q (b ⊗ₜ[R] c))
      rw [lTensor_tmul,mulRight_apply,hq,hq,lTensor_tmul,mulRight_apply,map_mul]
  | succ i =>
    change B ⊗[k] (tail k R B i).V at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul b x => rw [rel_right,relMap_tmul,relMap_tmul,rel_right,strip_right]

def relMap (i : ℕ) : RelWord k R B i →ₛₗ[φ] RelWord k D A i :=
  biMap k j (P:=rel k R B i) (Q:=rel k D A i) (relMapRaw k j D q i)
    (relMap_left k j D q hq i) (relMap_right k j D q hq i)

theorem rel_chain (i : ℕ) (x : RelWord k R B (i+1)) :
    relD k D A i (relMap k j D q hq (i+1) x) = relMap k j D q hq i (relD k R B i x) := by
  change relRaw k D A i (relMapRaw k j D q (i+1) x) = relMapRaw k j D q i (relRaw k R B i x)
  change B ⊗[k] (tail k R B i).V at x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a x =>
    rw [relMap_tmul]
    cases i with
    | zero =>
      rw [relRaw_zero,relRaw_zero]
      exact (hq a x).symm
    | succ i =>
      change R ⊗[k] (tail k R B i).V at x
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy]
      | tmul r x =>
        rw [strip_tmul,relRaw_succ,relRaw_succ,map_sub,relMap_tmul,relMap_tmul,
          ← strip_tmul,strip_d,map_smul,IsScalarTower.algebraMap_smul]

theorem bar_square (i : ℕ) (x : RelWord k R B i) :
    wordMap k j i (insertion k R B i x) = insertion k D A i (relMap k j D q hq i x) := by
  change wordRaw k j i (insertRaw k R B i x) = insertRaw k D A i (relMapRaw k j D q i x)
  cases i with
  | zero =>
    change B ⊗[R] B at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul a b =>
      rw [insert_zero]
      change j (a * b) = insertRaw k D A 0 (q (a ⊗ₜ[R] b))
      rw [hq,insert_zero,map_mul]
  | succ i =>
    change B ⊗[k] (tail k R B i).V at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul b x => rw [relMap_tmul,insert_tmul,insert_tmul,wordRaw_tmul,strip_insert k j D]

variable (S : Submonoid R)
variable (B) in
theorem rel_first (s : S) (x : B ⊗[R] B) :
    outside k R B (first k S s).val • (show RelWord k R B 0 from x) = (s:R) • x := by
  change outside k R B ((s:R) ⊗ₜ[k] (1:R)) • (show (rel k R B 0).V from x) = _
  rw [outside,Algebra.TensorProduct.map_tmul,map_one,Bi.act,map_one]
  change (mulLeft R (algebraMap R B s)).rTensor B x = _
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,hx,hy,smul_add]
  | tmul a b => rw [rTensor_tmul,mulLeft_apply,smul_tmul',Algebra.smul_def]

omit [IsScalarTower k R D] in
theorem rel_first_local (s : S) (x : A ⊗[D] A) :
    outside k R A (first k S s).val • (show RelWord k D A 0 from x) = (s:R) • x := by
  change outside k R A ((s:R) ⊗ₜ[k] (1:R)) • (show (rel k D A 0).V from x) = _
  rw [outside,Algebra.TensorProduct.map_tmul,map_one,Bi.act,map_one]
  change (mulLeft D (algebraMap R A s)).rTensor A x = _
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,hx,hy,smul_add]
  | tmul a b => rw [rTensor_tmul,mulLeft_apply,smul_tmul',Algebra.smul_def]

theorem rel_aug [IsLocalizedModule S j.toLinearMap] [IsLocalizedModule S q] :
    Function.Bijective (extend k S j (relMap k j D q hq 0)) := by
  let : Module R (RelWord k R B 0) := inferInstanceAs (Module R (B ⊗[R] B))
  let : Module R (RelWord k D A 0) := inferInstanceAs (Module R (A ⊗[D] A))
  let g : RelWord k R B 0 →ₗ[R] RelWord k D A 0 := q
  let : IsLocalizedModule S g := inferInstanceAs (IsLocalizedModule S q)
  exact aug_bij k j S _ g (fun x => rfl) (rel_first k B S) (rel_first_local k D S)

end Divisibility.InvariantHomology.Outside
