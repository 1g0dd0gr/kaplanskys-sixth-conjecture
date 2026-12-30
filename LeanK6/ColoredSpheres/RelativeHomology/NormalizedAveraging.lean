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

public import LeanK6.ColoredSpheres.RelativeHomology.AveragingFlip
public import LeanK6.ColoredSpheres.RibbonOperators.Word

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Normalized averaging for actions by algebra homomorphisms. The averaging operator is a
retraction, natural for equivariant maps and compatible with cyclic reordering.
-/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.PeriodMaps.InvariantIntegral
open LeanK6.TraceBounds.AntipodeTrace LeanK6.ColoredSpheres
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]
local notation "S" => antipode k (A := J)
local notation "ε" => counit (R := k) (A := J)
open LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.TraceBounds.Diagonal
variable (E : Integral k J)
variable {X Y Z : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z]
    (a : J →ₐ[k] Module.End k X) (b : J →ₐ[k] Module.End k Y)
    (c : J →ₐ[k] Module.End k Z)

theorem average_mem (x : X) : a E.e x ∈ invSpace a := by
  intro g
  rw [← mul_apply_eq_comp,← map_mul,E.left,map_smul,LinearMap.smul_apply]

def P : X →ₗ[k] invSpace a := (a E.e).codRestrict (invSpace a) (average_mem E a)
theorem P_val (x : X) : (P E a x).val = a E.e x := rfl
theorem P_inv (x : invSpace a) : P E a x.val = x := by
  apply Subtype.ext
  rw [P_val,LeanK6.ColoredSpheres.Braid.RibbonOperators.inv_apply,E.eps,one_smul]

theorem P_surjective : Function.Surjective (P E a) :=
  fun x => ⟨x.val,P_inv E a x⟩

theorem average_idem : (a E.e).comp (a E.e) = a E.e := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply,← mul_apply_eq_comp,← map_mul,E.left,E.eps,one_smul]

theorem P_action (g : J) (x : X) : P E a (a g x) = ε g • P E a x := by
  apply Subtype.ext
  change a E.e (a g x) = ε g • a E.e x
  rw [← mul_apply_eq_comp,← map_mul,E.right,map_smul,LinearMap.smul_apply]

theorem natural (f : X →ₗ[k] Y) (hf : Equivariant a b f) :
    (onInv a b f hf).comp (P E a) = (P E b).comp f := by
  exact LinearMap.ext (fun x => Subtype.ext (hf E.e x))

include E in
theorem inv_surjective (f : X →ₗ[k] Y) (hf : Equivariant a b f)
    (h : Function.Surjective f) : Function.Surjective (onInv a b f hf) := by
  intro y
  obtain ⟨x,hx⟩ := h y.val
  exact ⟨P E a x,(LinearMap.congr_fun (natural E a b f hf) x).trans
    (by rw [LinearMap.comp_apply,hx,P_inv])⟩

theorem pair_fixed_right (g : J) (x : X) {y : Y} (h : y ∈ invSpace b) :
    pair a b g (x ⊗ₜ[k] y) = a g x ⊗ₜ[k] y := by
  let r := ℛ k g
  have he : ∑ i ∈ r.index, ε (r.right i) • r.left i = g := by
    simpa only [map_sum,TensorProduct.rid_tmul,one_smul] using
      congrArg (TensorProduct.rid k J) (sum_tmul_counit_eq r)
  rw [pair_apply _ _ r]
  conv_rhs =>
    rw [← he,map_sum,LinearMap.sum_apply,TensorProduct.sum_tmul]
  simp only [h _,map_smul,LinearMap.smul_apply,TensorProduct.tmul_smul,
    TensorProduct.smul_tmul']

theorem pair_fixed_left (g : J) {x : X} (h : x ∈ invSpace a) (y : Y) :
    pair a b g (x ⊗ₜ[k] y) = x ⊗ₜ[k] b g y := by
  let r := ℛ k g
  rw [pair_apply _ _ r]
  conv_rhs =>
    rw [← sum_counit_smul r,map_sum,LinearMap.sum_apply,TensorProduct.tmul_sum]
  simp only [h _,map_smul,LinearMap.smul_apply,TensorProduct.tmul_smul,
    TensorProduct.smul_tmul']

theorem tensor_inv {x : X} {y : Y} (hx : x ∈ invSpace a) (hy : y ∈ invSpace b) :
    x ⊗ₜ[k] y ∈ invSpace (pair a b) := by
  intro g
  rw [pair_fixed_right a b g _ hy,hx g,TensorProduct.smul_tmul']

variable [FiniteDimensional k J] [CharZero k]
variable (hs : Function.Involutive (antipode k (A := J)))

include hs in
theorem cyclic (z : X ⊗[k] Y) :
    TensorProduct.comm k X Y (pair a b E.e z) =
      pair b a E.e (TensorProduct.comm k X Y z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add,hu,hv]
  | tmul x y =>
    let r := ℛ k E.e
    rw [pair_apply _ _ r,TensorProduct.comm_tmul,pair_eq,← cocommutative E hs,← r.eq]
    simp only [map_sum,LinearMap.sum_apply,TensorProduct.comm_tmul,pairAction_tmul]

end LeanK6.PeriodMaps.InvariantIntegral
