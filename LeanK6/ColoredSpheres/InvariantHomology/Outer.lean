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
The map Bᵉ → Aᵉ for A = S⁻¹B inverts both copies of S.  The kernel
criterion uses mathlib localization of the two tensor factors successively.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.Lift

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
  (S : Submonoid R) (j : B →ₐ[R] A) [IsLocalizedModule S j.toLinearMap]
local notation "T" => B ⊗[k] Bᵐᵒᵖ
local notation "L" => A ⊗[k] Aᵐᵒᵖ

def joint : T →ₐ[k] L :=
  Algebra.TensorProduct.map (j.restrictScalars k) (AlgHom.op (j.restrictScalars k))

omit [IsLocalizedModule S j.toLinearMap] in
theorem joint_tmul (a b : B) :
    joint k j (a ⊗ₜ[k] MulOpposite.op b) = j a ⊗ₜ[k] MulOpposite.op (j b) :=
  Algebra.TensorProduct.map_tmul _ _ _ _

omit [IsLocalizedModule S j.toLinearMap] in
theorem joint_out (p : R ⊗[k] R) :
    joint k j (outside k R B p) = outside k R A p := by
  induction p using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
  | tmul a b =>
    unfold outside
    rw [Algebra.TensorProduct.map_tmul,Algebra.TensorProduct.map_tmul]
    change joint k j (algebraMap R B a ⊗ₜ[k] MulOpposite.op (algebraMap R B b)) =
      algebraMap R A a ⊗ₜ[k] MulOpposite.op (algebraMap R A b)
    rw [joint_tmul,AlgHom.commutes,AlgHom.commutes]

omit [Algebra k R] [Algebra k B] [Algebra k A] [IsScalarTower k R B] [IsScalarTower k R A] in
include j in
theorem scalar_unit (s : S) : IsUnit (algebraMap R A s) := by
  obtain ⟨x,hx⟩ := (IsLocalizedModule.map_units j.toLinearMap s).smul_bijective
    (β:=A) |>.2 1
  change (s:R) • x = 1 at hx
  rw [Algebra.smul_def] at hx
  exact ⟨⟨_,x,hx,(Algebra.commutes _ _).symm.trans hx⟩,rfl⟩

include j in
omit [Algebra k B] [IsScalarTower k R B] in
theorem outer_unit (p : both k S) : IsUnit (outside k R A p.val) := by
  obtain ⟨a,b,hp⟩ := p.property
  rw [hp,outside,Algebra.TensorProduct.map_tmul]
  let l : A →ₐ[k] L := Algebra.TensorProduct.includeLeft
  let r : Aᵐᵒᵖ →ₐ[k] L := Algebra.TensorProduct.includeRight
  have he (x : A) (y : Aᵐᵒᵖ) : x ⊗ₜ[k] y = l x * r y := by
    change _ = (x ⊗ₜ[k] (1:Aᵐᵒᵖ)) * ((1:A) ⊗ₜ[k] y)
    rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  rw [he]
  exact ((scalar_unit S j a).map l).mul ((scalar_unit S j b).op.map r)

include j in
theorem joint_span (z : L) : ∃ (p : both k S) (t : T), outside k R A p.val * z = joint k j t := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨p,t,ht⟩ := hx
    obtain ⟨q,u,hu⟩ := hy
    refine ⟨p*q, outside k R B q.val*t + outside k R B p.val*u,?_⟩
    rw [Submonoid.coe_mul,map_mul,mul_add,mul_assoc,mul_assoc,hu,← mul_assoc,
      central k A q.val, mul_assoc,ht,map_add,map_mul,map_mul,joint_out,joint_out]
  | tmul x y =>
    obtain ⟨⟨b,p⟩,hb⟩ := IsLocalizedModule.surj S j.toLinearMap x
    obtain ⟨⟨c,q⟩,hc⟩ := IsLocalizedModule.surj S j.toLinearMap y.unop
    change (p:R) • x = j b at hb
    change (q:R) • y.unop = j c at hc
    refine ⟨⟨(p:R) ⊗ₜ[k] (q:R),p,q,rfl⟩, b ⊗ₜ[k] MulOpposite.op c,?_⟩
    rw [joint_tmul,← hb,← hc,outside, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.tmul_mul_tmul]
    rw [Algebra.smul_def,Algebra.smul_def,Algebra.commutes (q:R)]
    rfl

def swapSecond (U V : Type v) [Ring U] [Algebra k U] [Ring V] [Algebra k V] :
    U ⊗[k] Vᵐᵒᵖ ≃ₗ[k] V ⊗[k] U :=
  (TensorProduct.comm k U Vᵐᵒᵖ).trans ((MulOpposite.opLinearEquiv k).symm.rTensor U)

theorem swapSecond_tmul (U V : Type v) [Ring U] [Algebra k U] [Ring V] [Algebra k V]
    (x : U) (y : Vᵐᵒᵖ) : swapSecond k U V (x ⊗ₜ[k] y) = y.unop ⊗ₜ[k] x := by
  rw [swapSecond,LinearEquiv.trans_apply,TensorProduct.comm_tmul,LinearEquiv.rTensor_tmul]
  rfl

include j in
theorem joint_kill (z : T) (hz : joint k j z = 0) :
    ∃ p : both k S, outside k R B p.val * z = 0 := by
  let f := TensorProduct.AlgebraTensorModule.rTensor k Bᵐᵒᵖ j.toLinearMap
  let g := TensorProduct.AlgebraTensorModule.rTensor k A j.toLinearMap
  have h (t : T) : g (swapSecond k A B (f t)) = swapSecond k A A (joint k j t) := by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y =>
      rw [show y = MulOpposite.op y.unop from rfl,joint_tmul,swapSecond_tmul]
      unfold f g
      rw [TensorProduct.AlgebraTensorModule.rTensor_tmul,swapSecond_tmul,
        TensorProduct.AlgebraTensorModule.rTensor_tmul]
      rfl
  have ht := h z
  rw [hz,map_zero] at ht
  obtain ⟨b,hb⟩ := (IsLocalizedModule.eq_zero_iff S g).mp ht
  let w := outside k R B ((1:R) ⊗ₜ[k] (b:R))
  have he (t : T) : swapSecond k A B (f (w*t)) = (b:R) • swapSecond k A B (f t) := by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [mul_add,map_add,smul_add,hx,hy]
    | tmul x y =>
      unfold w outside f
      rw [Algebra.TensorProduct.map_tmul,map_one,Algebra.TensorProduct.tmul_mul_tmul,
        one_mul,TensorProduct.AlgebraTensorModule.rTensor_tmul,
        TensorProduct.AlgebraTensorModule.rTensor_tmul,swapSecond_tmul,swapSecond_tmul,
        TensorProduct.smul_tmul',Algebra.smul_def, Algebra.commutes]
      rfl
  have hw : f (w*z) = 0 := (swapSecond k A B).injective
    (((he z).trans hb).trans (map_zero _).symm)
  obtain ⟨a,ha⟩ := (IsLocalizedModule.eq_zero_iff S f).mp hw
  refine ⟨⟨(a:R) ⊗ₜ[k] (b:R),a,b,rfl⟩,?_⟩
  change (a:R) • (w*z) = 0 at ha
  have he' : (a:R) ⊗ₜ[k] (b:R) = ((a:R) ⊗ₜ[k] (1:R)) * ((1:R) ⊗ₜ[k] (b:R)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  change outside k R B ((a:R) ⊗ₜ[k] (b:R)) * z = 0
  rw [he',map_mul,mul_assoc]
  change outside k R B ((a:R) ⊗ₜ[k] (1:R)) * (w*z) = 0
  rw [outside,Algebra.TensorProduct.map_tmul,map_one]
  have hsm (t : T) : (algebraMap R B a ⊗ₜ[k] (1:Bᵐᵒᵖ))*t = (a:R) • t := by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [mul_add,hx,hy,smul_add]
    | tmul x y => rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul,TensorProduct.smul_tmul',Algebra.smul_def]
  exact (hsm _).trans ha

end Divisibility.InvariantHomology.Outside
