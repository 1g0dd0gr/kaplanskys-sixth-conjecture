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
Right multiplication on K/K² factors through the quotient algebra.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.Conormal

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace Divisibility.InvariantHomology
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.PeriodMaps.InvariantIntegral LeanK6.TraceBounds.Diagonal LeanK6.TraceBounds.AntipodeTrace
open LeanK6.ColoredSpheres.Braid.Tails
variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]

namespace Conormal
variable {F A : Type*} [Ring F] [Algebra k F] [Ring A] [Algebra k A]
  {σ : J →ₐ[k] Module.End k F} {ρ : J →ₐ[k] Module.End k A} {T : Crossing k J}
  (q : F →ₐ[k] A)

/-- Multiplication by a fixed element of F. -/
def right (b : F) : Module.End k (K q) :=
  ((LinearMap.mulRight k b).comp (K q).subtype).codRestrict _
    (fun x => Ideal.mul_mem_right b (I q) x.property)

theorem right_val (b : F) (x : K q) : (right q b x).val = x.val * b := rfl

def below (b : F) : Module.End k (Space q) :=
  (square q).mapQ (square q) (right q b)
    (fun x hx => Ideal.mul_mem_right b (I q * I q) (a:=x.val) hx)

theorem below_cls (b : F) (x : K q) :
    below q b (cls q x) = cls q (right q b x) := rfl

theorem below_eq {b c : F} (h : q b = q c) : below q b = below q c := by
  apply operate_ext
  intro x
  rw [below_cls,below_cls,cls_eq,right_val,right_val,← mul_sub]
  apply Ideal.mul_mem_mul (show x.val ∈ I q from x.property)
  change q (b-c) = 0
  rw [map_sub,h,sub_self]

variable (hq : Function.Surjective q)

def descend (a : A) : Module.End k (Space q) := below q (hq a).choose

theorem descend_eq (b : F) : descend q hq (q b) = below q b :=
  below_eq q (hq (q b)).choose_spec

/-- The action does not depend on the lift of the second variable. -/
def act : Space q →ₗ[k] A →ₗ[k] Space q :=
  LinearMap.flip (show A →ₗ[k] Module.End k (Space q) from
    { toFun := descend q hq
      map_add' := by
        intro a b
        obtain ⟨x,rfl⟩ := hq a
        obtain ⟨y,rfl⟩ := hq b
        rw [← map_add,descend_eq,descend_eq,descend_eq]
        apply operate_ext
        intro z
        rw [LinearMap.add_apply,below_cls,below_cls,below_cls,← map_add]
        apply congrArg (cls q)
        exact Subtype.ext (by rw [right_val,mul_add]; rfl)
      map_smul' := by
        intro c a
        obtain ⟨x,rfl⟩ := hq a
        rw [← map_smul,descend_eq,descend_eq]
        apply operate_ext
        intro z
        rw [LinearMap.smul_apply,below_cls,below_cls,← map_smul]
        apply congrArg (cls q)
        exact Subtype.ext (by rw [right_val,mul_smul_comm]; rfl) })

theorem act_cls (x : K q) (b : F) :
    act q hq (cls q x) (q b) = cls q (right q b x) := by
  change descend q hq (q b) (cls q x) = _
  rw [descend_eq,below_cls]

end Conormal
end Divisibility.InvariantHomology
