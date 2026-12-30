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
Base change maps on balanced tensor products and chain complexes.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.Extend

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

section Induction
variable {F : Type*} [Ring F] {M N : Type*} [AddCommGroup M] [Module k M] [Module Fᵐᵒᵖ M]
  [AddCommGroup N] [Module k N] [Module F N]

theorem pairs_induction {P : Tens k F M N → Prop}
    (pure : ∀ x y, P (Bar.pair F k x y))
    (add : ∀ x y, P x → P y → P (x + y)) (z : Tens k F M N) : P z := by
  induction z using Submodule.Quotient.induction_on with
  | H z =>
    change P ((bal k F M N).mkQ z)
    induction z using TensorProduct.inductionOn with
    | tmul x y => exact pure x y
    | add x y hx hy => rw [map_add]; exact add _ _ hx hy

theorem tens_pair {W : Type*} [Algebra k F] [IsScalarTower k F N]
    [AddCommGroup W] [Module k W] [Module F W] [IsScalarTower k F W]
    (f : N →ₗ[F] W) (x : M) (y : N) :
    tens k M f (Bar.pair F k x y) = Bar.pair F k x (f y) := tens_pure f x y
end Induction

omit [IsLocalizedModule S j.toLinearMap] in
theorem joint_coeff (t : T) (b : B) :
    j (MulOpposite.op t • b) = MulOpposite.op (joint k j t) • j b := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,MulOpposite.op_add,add_smul,hx,hy]
  | tmul x y =>
    rw [show y = MulOpposite.op y.unop from rfl,joint_tmul,coeff_act,coeff_act,
      map_mul,map_mul]

variable {U : Type v} [AddCommGroup U] [Module (A ⊗[k] Aᵐᵒᵖ) U] [Module k U] [IsScalarTower k (A ⊗[k] Aᵐᵒᵖ) U]

def ground (f : X →ₛₗ[φ] U) : X →ₗ[k] U where
  toFun := f
  map_add' := map_add f
  map_smul' c x := by
    rw [← IsScalarTower.algebraMap_smul T c,map_smulₛₗ]
    change joint k j (algebraMap k T c) • f x = c • f x
    rw [AlgHom.commutes,IsScalarTower.algebraMap_smul]

def induceK (f : X →ₛₗ[φ] U) : Tens k T B X →ₗ[k] Tens k L A U :=
  (bal k T B X).mapQ (bal k L A U)
    (TensorProduct.map (j.restrictScalars k).toLinearMap (ground k j f)) (by
      apply Submodule.span_le.mpr
      rintro _ ⟨u,t,x,rfl⟩
      rw [SetLike.mem_coe,Submodule.mem_comap,map_sub,TensorProduct.map_tmul,
        TensorProduct.map_tmul]
      change (j (MulOpposite.op t • u)) ⊗ₜ[k] (f x) - j u ⊗ₜ[k] f (t • x) ∈ _
      rw [joint_coeff,map_smulₛₗ]
      exact Submodule.subset_span ⟨j u,joint k j t,f x,rfl⟩)

omit [IsLocalizedModule S j.toLinearMap] in
theorem induceK_pair (f : X →ₛₗ[φ] U) (u : B) (x : X) :
    induceK k j f (π u x) = π' (j u) (f x) := by
  unfold induceK Bar.pair
  rw [Submodule.mkQ_apply, Submodule.mapQ_apply, TensorProduct.map_tmul]
  rfl

def induce (f : X →ₛₗ[φ] U) : Tens k T B X →ₗ[R] Tens k L A U where
  toFun := induceK k j f
  map_add' := map_add _
  map_smul' r z := by
    change induceK k j f (r • z) = r • induceK k j f z
    induction z using pairs_induction k with
    | pure u x =>
      rw [← pair_smul,induceK_pair,induceK_pair,map_smul,pair_smul]
    | add x y hx hy => rw [smul_add,map_add,hx,hy,map_add,smul_add]

omit [IsLocalizedModule S j.toLinearMap] in
theorem induce_pair (f : X →ₛₗ[φ] U) (u : B) (x : X) :
    induce k j f (π u x) = π' (j u) (f x) := induceK_pair k j _ _ _

omit [Module k X] [IsScalarTower k (B ⊗[k] Bᵐᵒᵖ) X]
    [Module k Y] [IsScalarTower k (B ⊗[k] Bᵐᵒᵖ) Y] in
theorem loc_linear (f : X →ₗ[T] Y) (g : L) (z : Space k S j X) :
    loc k S B f (g • z) = g • (show Space k S j Y from loc k S B f z) := by
  obtain ⟨p,t,ht⟩ := joint_span k S j g
  apply (act_bij k S p).1
  change outside k R B p.val • loc k S B f (localAction k S j X g z) =
    outside k R B p.val • localAction k S j Y g (loc k S B f z)
  rw [← map_smul,localAction_spec k S j ht,localAction_spec k S j ht,map_smul]

def locL (f : X →ₗ[T] Y) : Space k S j X →ₗ[L] Space k S j Y where
  toFun := loc k S B f
  map_add' := map_add (loc k S B f)
  map_smul' := loc_linear k S j f

omit [Module k X] [IsScalarTower k (B ⊗[k] Bᵐᵒᵖ) X]
    [Module k Y] [IsScalarTower k (B ⊗[k] Bᵐᵒᵖ) Y] in
theorem locL_base (f : X →ₗ[T] Y) (x : X) :
    locL k S j f (base k S j X x) = base k S j Y (f x) :=
  loc_frac k S B f x 1

theorem induce_nat (f : X →ₗ[T] Y) (z : Tens k T B X) :
    tensR k R A (locL k S j f) (induce k j (base k S j X) z) =
    induce k j (base k S j Y) (tensR k R B f z) := by
  induction z using pairs_induction k with
  | add x y hx hy => simp only [map_add,hx,hy]
  | pure u x =>
    change tens k A _ (induce k j _ (π u x)) = induce k j _ (tens k B f (π u x))
    rw [induce_pair,tens_pair,tens_pair,induce_pair,locL_base]

end Divisibility.InvariantHomology.Outside
