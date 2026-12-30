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
The coefficient actions both factor through multiplication of denominators.
Extend the fraction pairing, first in the coefficient and then in the ring.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.Functor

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

set_option warn.classDefReducibility false
attribute [local instance low] coeffCommutes tensModule
variable (k : Type u) {R B A : Type v} [Field k] [CommRing R] [Algebra k R]
  [Ring B] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
  [Ring A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
  (S : Submonoid R) (j : B →ₐ[R] A) [IsLocalizedModule S j.toLinearMap]
local notation "T" => B ⊗[k] Bᵐᵒᵖ
local notation "L" => A ⊗[k] Aᵐᵒᵖ

variable {X Y : Type v} [AddCommGroup X] [Module (B ⊗[k] Bᵐᵒᵖ) X]
  [AddCommGroup Y] [Module (B ⊗[k] Bᵐᵒᵖ) Y]

variable [Module k X] [IsScalarTower k (B ⊗[k] Bᵐᵒᵖ) X]
  [Module k Y] [IsScalarTower k (B ⊗[k] Bᵐᵒᵖ) Y]
local notation "π" => Bar.pair (B ⊗[k] Bᵐᵒᵖ) k
local notation "π'" => Bar.pair (A ⊗[k] Aᵐᵒᵖ) k
local notation "φ" => AlgHom.toRingHom (joint k j)

local notation "H" => LocalizedModule S (Tens k T B X)

variable (X) in
def pairR : B →ₗ[R] Space k S j X →ₗ[k] H where
  toFun := bilinear k S B X
  map_add' := map_add (bilinear k S B X)
  map_smul' := by
    intro r u
    apply LinearMap.ext
    intro z
    change pairFrac k S B X (r • u) z = r • pairFrac k S B X u z
    change At k S B X at z
    induction z using casesFrac k S B with
    | h x p => rw [pairFrac_mk,pairFrac_mk,LocalizedModule.smul'_mk,pair_smul]

variable (X) in
def pairLift : A →ₗ[R] Space k S j X →ₗ[k] H :=
  IsLocalizedModule.lift S j.toLinearMap (pairR k S j X) (fun s => by
    rw [← (Algebra.lsmul R (A:=Localization S) R (Space k S j X →ₗ[k] H)).commutes]
    exact (IsLocalization.map_units (Localization S) s).map _)

omit [Algebra k A] [IsScalarTower k R A] in
theorem pairLift_smul (r : R) (u : A) (z : Space k S j X) :
    r • pairLift k S j X u z = pairLift k S j X (r • u) z := by
  rw [map_smul,LinearMap.smul_apply]

omit [Algebra k A] [IsScalarTower k R A] in
theorem pairLift_base (b : B) (z : Space k S j X) :
    pairLift k S j X (j b) z = pairFrac k S B X b z := by
  change pairLift k S j X (j.toLinearMap b) z = _
  rw [pairLift,IsLocalizedModule.lift_apply]
  rfl

theorem pairLift_joint (u : A) (z : Space k S j X) (t : T) :
    pairLift k S j X (MulOpposite.op (joint k j t) • u) z =
      pairLift k S j X u (joint k j t • z) := by
  obtain ⟨⟨b,p⟩,hp⟩ := IsLocalizedModule.surj S j.toLinearMap u
  change (p:R) • u = j b at hp
  apply IsLocalizedModule.smul_injective (LocalizedModule.mkLinearMap S (Tens k T B X)) p
  simp only [Submonoid.smul_def,pairLift_smul,smul_comm (p:R) (MulOpposite.op (joint k j t)),
    hp,← joint_coeff,pairLift_base]
  change pairFrac k S B X (MulOpposite.op t • b) z =
    pairFrac k S B X b (localAction k S j X (joint k j t) z)
  rw [localAction_joint]
  change At k S B X at z
  induction z using casesFrac k S B with
  | h x p =>
    rw [smul_frac,pairFrac_mk,pairFrac_mk,pair_balance]

omit [Algebra k B] [IsScalarTower k R B] [IsLocalizedModule S j.toLinearMap] in
theorem out_coeff (q : both k S) (a : A) :
    MulOpposite.op (outside k R A q.val) • a = (collapse k S q : R) • a := by
  change _ = Algebra.TensorProduct.lmul' k q.val • a
  obtain ⟨x,y,hq⟩ := q.property
  rw [hq,outside,Algebra.TensorProduct.map_tmul,Algebra.TensorProduct.lmul'_apply_tmul]
  change MulOpposite.op (algebraMap R A x ⊗ₜ[k] MulOpposite.op (algebraMap R A y)) • a =
    ((x:R) * (y:R)) • a
  rw [coeff_act,← Algebra.commutes,← Algebra.smul_def,← Algebra.smul_def,mul_smul,smul_comm]

theorem pairLift_balanced (u : A) (z : Space k S j X) (g : L) :
    pairLift k S j X (MulOpposite.op g • u) z =
      pairLift k S j X u (g • z) := by
  obtain ⟨p,t,ht⟩ := joint_span k S j g
  apply IsLocalizedModule.smul_injective (LocalizedModule.mkLinearMap S (Tens k T B X)) (collapse k S p)
  simp only [Submonoid.smul_def,pairLift_smul,
    smul_comm (collapse k S p : R) (MulOpposite.op g),← out_coeff]
  rw [← mul_smul,← MulOpposite.op_mul,ht,pairLift_joint]
  conv_rhs => rw [← joint_out k j,pairLift_joint,joint_out,← mul_smul,ht]

variable (X) in
def descend : Tens k L A (Space k S j X) →ₗ[k] H :=
  (bal k L A (Space k S j X)).liftQ
    (TensorProduct.lift ((pairLift k S j X).restrictScalars k)) (by
      apply Submodule.span_le.mpr
      rintro _ ⟨u,t,z,rfl⟩
      rw [SetLike.mem_coe,mem_ker,map_sub,TensorProduct.lift.tmul,TensorProduct.lift.tmul,
        sub_eq_zero]
      exact pairLift_balanced k S j u z t)

theorem descend_induce (x : Tens k T B X) :
    descend k S j X (induce k j (base k S j X) x) = LocalizedModule.mk x (1:S) := by
  induction x using pairs_induction k with
  | add x y hx hy => rw [map_add,map_add,hx,hy,frac_add_same]
  | pure b x =>
    rw [induce_pair]
    unfold descend Bar.pair
    rw [Submodule.mkQ_apply, Submodule.liftQ_apply, TensorProduct.lift.tmul,
      restrictScalars_apply,pairLift_base]
    change pairFrac k S B X b (frac k S B x 1) = _
    rw [pairFrac_mk,map_one]
    rfl

end Divisibility.InvariantHomology.Outside
