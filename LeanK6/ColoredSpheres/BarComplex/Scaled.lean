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

public import LeanK6.ColoredSpheres.BarComplex.Den

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
# Denominator contraction

A global frame with expansion equal to scalar multiplication by s
contracts the relative complex up to that factor. In contrast to a
global splitting, this is available for a basis defined only locally.
-/
noncomputable section
open Module TensorProduct
namespace LeanK6.ColoredSpheres.Bar
universe u v
variable {k : Type u} {R B : Type v} [Field k] [CommRing R] [Ring B]
  [Algebra k R] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
  {ι : Type*} [Fintype ι] (e : ι → B) (f : ι → B →ₗ[R] R)
  (s : R) (he : ∀ x, ∑ i, f i x • e i = s • x)

variable (k) in
def scaledShift (n : ℕ) : (rel k R B (n+1)).V →ₗ[k] (rel k R B (n+2)).V :=
  ∑ i, (TensorProduct.mk k B (tail k R B (n+1)).V (e i)).comp
    (((f i).restrictScalars k).rTensor (tail k R B n).V)

variable (k) in
def scaledShiftZero : (rel k R B 0).V →ₗ[k] (rel k R B 1).V :=
  ∑ i, (TensorProduct.mk k B B (e i)).comp
    (((TensorProduct.lid R B).toLinearMap.comp ((f i).rTensor B)).restrictScalars k)

theorem scaledShift_tmul (n : ℕ) (a : B) (x : (tail k R B n).V) :
    scaledShift k e f n (a ⊗ₜ[k] x) = ∑ i, e i ⊗ₜ[k] (f i a ⊗ₜ[k] x) := by
  simp only [scaledShift,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.rTensor_tmul,
    LinearMap.restrictScalars_apply,TensorProduct.mk_apply]

theorem scaledShiftZero_tmul (a b : B) :
    scaledShiftZero k e f (a ⊗ₜ[R] b) = ∑ i, e i ⊗ₜ[k] (f i a • b) := by
  unfold scaledShiftZero
  erw [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change e i ⊗ₜ[k] TensorProduct.lid R B
    (((f i).rTensor B) (a ⊗ₜ[R] b)) = _
  rw [LinearMap.rTensor_tmul,TensorProduct.lid_tmul]

include he in
theorem scaledShift_main (n : ℕ) (a : B) (x : (tail k R B n).V) :
    relRaw k R B (n+1) (scaledShift k e f n (a ⊗ₜ[k] x)) =
    (s • a) ⊗ₜ[k] x - ∑ i, e i ⊗ₜ[k] tailD k R B n (f i a ⊗ₜ[k] x) := by
  rw [scaledShift_tmul,map_sum]
  calc
    _ = ∑ i, ((f i a • e i) ⊗ₜ[k] x - e i ⊗ₜ[k] tailD k R B n (f i a ⊗ₜ[k] x)) :=
      Finset.sum_congr rfl fun i _ => relRaw_succ n (e i) (f i a) x
    _ = _ := by rw [Finset.sum_sub_distrib, ← TensorProduct.sum_tmul,he]

include he in
theorem scaledContraction_zero (x : B ⊗[k] B) :
    relRaw k R B 1 (scaledShift k e f 0 x) = s • x - scaledShiftZero k e f (relRaw k R B 0 x) := by
  change B ⊗[k] B at x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,smul_add,hx,hy,add_sub_add_comm]
  | tmul a b =>
    rw [smul_tmul']
    erw [scaledShift_main e f s he 0 a b,relRaw_zero,scaledShiftZero_tmul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => congrArg (fun v => e i ⊗ₜ[k] v) (tailD_zero (k := k) (f i a) b)

include he in
theorem scaledContraction_step (n : ℕ) (x : B ⊗[k] (tail k R B (n+1)).V) :
    relRaw k R B (n+2) (scaledShift k e f (n+1) x) =
    s • x - scaledShift k e f n (relRaw k R B (n+1) x) := by
  change B ⊗[k] (tail k R B (n+1)).V at x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,smul_add,hx,hy,add_sub_add_comm]
  | tmul a z =>
    change R ⊗[k] (tail k R B n).V at z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add,map_add,smul_add,hx,hy,add_sub_add_comm]
    | tmul r y =>
      rw [smul_tmul',scaledShift_main e f s he,relRaw_succ,map_sub,scaledShift_tmul,scaledShift_tmul,← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [tailD_succ,tail_left,TensorProduct.tmul_sub,map_smul,
        smul_eq_mul,mul_comm r]


variable (k) in
include he in
theorem scaledExact (n : ℕ) (x : RelWord k R B (n+1)) (hx : relD k R B n x = 0) :
    den k B _ s x ∈ LinearMap.range (relD k R B (n+1)) := by
  change relRaw k R B n x = 0 at hx
  refine ⟨scaledShift k e f n x,?_⟩
  change relRaw k R B (n+1) (scaledShift k e f n x) = _
  rw [den_rel]
  cases n with
  | zero => erw [scaledContraction_zero (k:=k) e f s he x,hx,map_zero,sub_zero]
  | succ n => erw [scaledContraction_step (k:=k) e f s he n x,hx,map_zero,sub_zero]

end LeanK6.ColoredSpheres.Bar

