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

public import LeanK6.ColoredSpheres.BarComplex.Relative

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
# Exactness of the extended bar resolution

A basis over the central subalgebra is sufficient. We split the first
B-slot into its R-coordinates and move each coefficient to the first
internal R-slot. This is a k-linear contraction, not an assertion that
the homotopy is B-bilinear.
-/
noncomputable section
open Module TensorProduct
namespace LeanK6.ColoredSpheres.Bar
universe u v
variable {k : Type u} {R B : Type v} [Field k] [CommRing R] [Ring B]
  [Algebra k R] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
  {ι : Type*} [Fintype ι] (e : Basis ι R B)

variable (k) in
def shift (n : ℕ) : (rel k R B (n+1)).V →ₗ[k] (rel k R B (n+2)).V :=
  ∑ i, (TensorProduct.mk k B (tail k R B (n+1)).V (e i)).comp
    (((e.coord i).restrictScalars k).rTensor (tail k R B n).V)

variable (k) in
def shiftZero : (rel k R B 0).V →ₗ[k] (rel k R B 1).V :=
  ∑ i, (TensorProduct.mk k B B (e i)).comp
    (((TensorProduct.lid R B).toLinearMap.comp ((e.coord i).rTensor B)).restrictScalars k)

theorem shift_tmul (n : ℕ) (a : B) (x : (tail k R B n).V) :
    shift k e n (a ⊗ₜ[k] x) = ∑ i, e i ⊗ₜ[k] (e.repr a i ⊗ₜ[k] x) := by
  simp only [shift,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.rTensor_tmul,
    LinearMap.restrictScalars_apply,Basis.coord_apply,TensorProduct.mk_apply]

theorem shiftZero_tmul (a b : B) :
    shiftZero k e (a ⊗ₜ[R] b) = ∑ i, e i ⊗ₜ[k] (e.repr a i • b) := by
  unfold shiftZero
  erw [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change e i ⊗ₜ[k] TensorProduct.lid R B
    (((e.coord i).rTensor B) (a ⊗ₜ[R] b)) = _
  rw [LinearMap.rTensor_tmul,TensorProduct.lid_tmul]
  rfl

theorem shift_main (n : ℕ) (a : B) (x : (tail k R B n).V) :
    relRaw k R B (n+1) (shift k e n (a ⊗ₜ[k] x)) =
    a ⊗ₜ[k] x - ∑ i, e i ⊗ₜ[k] tailD k R B n (e.repr a i ⊗ₜ[k] x) := by
  rw [shift_tmul,map_sum]
  calc
    _ = ∑ i, ((e.repr a i • e i) ⊗ₜ[k] x - e i ⊗ₜ[k] tailD k R B n (e.repr a i ⊗ₜ[k] x)) :=
      Finset.sum_congr rfl fun i _ => relRaw_succ n (e i) (e.repr a i) x
    _ = _ := by rw [Finset.sum_sub_distrib, ← TensorProduct.sum_tmul,e.sum_repr]

theorem contraction_zero (x : (rel k R B 1).V) :
    relRaw k R B 1 (shift k e 0 x) = x - shiftZero k e (relRaw k R B 0 x) := by
  change B ⊗[k] B at x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy,add_sub_add_comm]
  | tmul a b =>
    erw [shift_main e 0 a b,relRaw_zero,shiftZero_tmul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => congrArg (fun v => e i ⊗ₜ[k] v) (tailD_zero (k := k) (e.repr a i) b)

theorem contraction_step (n : ℕ) (x : (rel k R B (n+2)).V) :
    relRaw k R B (n+2) (shift k e (n+1) x) =
    x - shift k e n (relRaw k R B (n+1) x) := by
  change B ⊗[k] (tail k R B (n+1)).V at x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy,add_sub_add_comm]
  | tmul a z =>
    change R ⊗[k] (tail k R B n).V at z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add,map_add,hx,hy,add_sub_add_comm]
    | tmul r y =>
      rw [shift_main,relRaw_succ,map_sub,shift_tmul,shift_tmul,← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [tailD_succ,tail_left,TensorProduct.tmul_sub,map_smul,Finsupp.smul_apply,
        smul_eq_mul,mul_comm r]

variable (k) in
include e in
theorem exact_relative (n : ℕ) :
    LinearMap.range (relD k R B (n+1)) = LinearMap.ker (relD k R B n) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact relRaw_zero₂ n x
  · intro x hx
    change relRaw k R B n x = 0 at hx
    refine ⟨shift k e n x,?_⟩
    change relRaw k R B (n+1) (shift k e n x) = x
    cases n with
    | zero => erw [contraction_zero e x,hx,map_zero,sub_zero]
    | succ n => rw [contraction_step,hx,map_zero,sub_zero]

end LeanK6.ColoredSpheres.Bar

