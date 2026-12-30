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
Actions on a localized bimodule. Denominators in both slots act by
bijections, so the full localized enveloping algebra acts uniquely.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.Outer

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

variable {X Y : Type v} [AddCommGroup X] [Module (B ⊗[k] Bᵐᵒᵖ) X]
  [AddCommGroup Y] [Module (B ⊗[k] Bᵐᵒᵖ) Y]

theorem act_bij (p : both k S) :
    Function.Bijective (fun z : At k S B X => outside k R B p.val • z) := by
  constructor
  · intro x y h
    induction x using casesFrac k S B with
    | h x q =>
      induction y using casesFrac k S B with
      | h y r =>
        simp only [smul_frac] at h
        obtain ⟨t,ht⟩ := (frac_eq k S B _ _ _ _).mp h
        apply (frac_eq k S B _ _ _ _).mpr
        refine ⟨t*p,?_⟩
        unfold act at *
        simp only [Submonoid.coe_mul,map_mul,← mul_smul,mul_assoc] at *
        rw [central k B p.val (outside k R B r.val), central k B p.val (outside k R B q.val)] at ht
        exact ht
  · intro z
    induction z using casesFrac k S B with
    | h x q =>
      refine ⟨frac k S B x (p*q),?_⟩
      simp only [smul_frac]
      exact frac_cancel k S B x p q

include j in
theorem local_action_exists (g : L) (z : At k S B X) :
    ∃ w : At k S B X, ∀ (q : both k S) (t : T),
      outside k R A q.val * g = joint k j t → outside k R B q.val • w = t • z := by
  obtain ⟨p,u,hu⟩ := joint_span k S j g
  obtain ⟨w,hw⟩ := (act_bij k S p).2 (u • z)
  change outside k R B p.val • w = u • z at hw
  refine ⟨w, fun q t ht => ?_⟩
  have he : joint k j (outside k R B q.val*u - outside k R B p.val*t) = 0 := by
    rw [map_sub,map_mul,map_mul,joint_out,joint_out,← hu,← ht,← mul_assoc,← mul_assoc,
      central k A p.val,sub_self]
  obtain ⟨s,hs⟩ := joint_kill k S j _ he
  rw [mul_sub,sub_eq_zero] at hs
  apply (act_bij k S s).1
  apply (act_bij k S p).1
  change outside k R B p.val • outside k R B s.val • outside k R B q.val • w =
    outside k R B p.val • outside k R B s.val • t • z
  rw [← mul_smul, central k B s.val, mul_smul, ← mul_smul (outside k R B p.val),
    central k B q.val, mul_smul,hw,← mul_smul (outside k R B p.val),
    central k B s.val (outside k R B p.val),mul_smul,
    ← mul_smul (outside k R B q.val),← mul_smul (outside k R B p.val),
    ← mul_smul,hs,mul_smul]

variable (X) in
def localAction (g : L) (z : At k S B X) := (local_action_exists k S j g z).choose

theorem localAction_spec {g : L} {q : both k S} {t : T}
    (h : outside k R A q.val * g = joint k j t) (z : At k S B X) :
    outside k R B q.val • localAction k S j X g z = t • z :=
  (local_action_exists k S j g z).choose_spec q t h

theorem localAction_joint (t : T) (z : At k S B X) :
    localAction k S j X (joint k j t) z = t • z := by
  simpa only [Submonoid.coe_one,map_one,one_smul] using
    localAction_spec k S j (q:=1) (g:=joint k j t) (t:=t) (by rw [Submonoid.coe_one,map_one,one_mul]) z

variable (X) in
/-- The Rᵉ-localization as a module for the localized enveloping algebra. -/
def Space := let _ := j; At k S B X

instance : AddCommGroup (Space k S j X) := inferInstanceAs (AddCommGroup (At k S B X))
instance : Module k (Space k S j X) := inferInstanceAs (Module k (At k S B X))

instance : Module L (Space k S j X) where
  smul := localAction k S j X
  one_smul := by
    intro z
    change At k S B X at z
    change localAction k S j X 1 z = z
    rw [← map_one (joint k j),localAction_joint,one_smul]
  mul_smul := by
    intro a b z
    change At k S B X at z
    obtain ⟨p,t,ht⟩ := joint_span k S j a
    obtain ⟨q,u,hu⟩ := joint_span k S j b
    have he : outside k R A (p*q : both k S).val * (a*b) = joint k j (t*u) := by
      rw [Submonoid.coe_mul,map_mul,map_mul,← ht,← hu,mul_assoc,mul_assoc,← mul_assoc a,
        central k A q.val a, mul_assoc]
    apply (act_bij k S (p*q)).1
    change outside k R B (p*q : both k S).val • localAction k S j X (a*b) z =
      outside k R B (p*q : both k S).val • localAction k S j X a (localAction k S j X b z)
    rw [localAction_spec k S j he, Submonoid.coe_mul,map_mul,central k B q.val,
      mul_smul (outside k R B q.val),localAction_spec k S j ht,← mul_smul,← central k B q.val t,mul_smul t (outside k R B q.val),
      localAction_spec k S j hu,mul_smul]
  smul_add := by
    intro a x y
    obtain ⟨p,t,ht⟩ := joint_span k S j a
    apply (act_bij k S p).1
    change outside k R B p.val • localAction k S j X a (x+y) =
      outside k R B p.val • (localAction k S j X a x + localAction k S j X a y)
    rw [smul_add,localAction_spec k S j ht,localAction_spec k S j ht,
      localAction_spec k S j ht,smul_add]
  smul_zero := by
    intro a
    obtain ⟨p,t,ht⟩ := joint_span k S j a
    apply (act_bij k S p).1
    change outside k R B p.val • localAction k S j X a 0 = outside k R B p.val • (0 : At k S B X)
    rw [localAction_spec k S j ht,smul_zero,smul_zero]
  add_smul := by
    intro a b z
    change At k S B X at z
    obtain ⟨p,t,ht⟩ := joint_span k S j a
    obtain ⟨q,u,hu⟩ := joint_span k S j b
    have he : outside k R A (p*q : both k S).val * (a+b) =
        joint k j (outside k R B q.val*t + outside k R B p.val*u) := by
      rw [Submonoid.coe_mul,map_mul,mul_add,mul_assoc,mul_assoc,hu,← mul_assoc,
        central k A q.val, mul_assoc,ht,map_add,map_mul,map_mul,joint_out,joint_out]
    apply (act_bij k S (p*q)).1
    change outside k R B (p*q : both k S).val • localAction k S j X (a+b) z =
      outside k R B (p*q : both k S).val • (localAction k S j X a z + localAction k S j X b z)
    rw [localAction_spec k S j he,smul_add,Submonoid.coe_mul,map_mul,mul_smul,mul_smul,
      localAction_spec k S j hu,← mul_smul (outside k R B p.val),central k B q.val,
      mul_smul,localAction_spec k S j ht,add_smul,mul_smul,mul_smul]
  zero_smul := by
    intro z
    change At k S B X at z
    change localAction k S j X 0 z = 0
    rw [← map_zero (joint k j),localAction_joint]
    exact zero_smul T z

instance : IsScalarTower k L (Space k S j X) :=
  IsScalarTower.of_algebraMap_smul (A:=L) fun r x => by
    change localAction k S j X (algebraMap k L r) x = r • (x : At k S B X)
    rw [← (joint k j).commutes]
    exact (localAction_joint k S j (algebraMap k T r) x).trans (IsScalarTower.algebraMap_smul T r (show At k S B X from x))

end Divisibility.InvariantHomology.Outside
