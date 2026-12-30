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
The fraction (u ⊗ x)/(a ⊗ b) is sent to (u ⊗ x)/(ab).
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.Local

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace Divisibility.InvariantHomology.Outside
open Module LinearMap TensorProduct
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Bar
open scoped LeanK6.ColoredSpheres.Bar
attribute [local instance low] coeffCommutes tensModule
universe u v
variable (k : Type u) {R : Type v} [Field k] [CommRing R] [Algebra k R]
  (S : Submonoid R) (B : Type v) [Ring B] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
  {X Y : Type v} [AddCommGroup X] [Module (B ⊗[k] Bᵐᵒᵖ) X] [Module k X]
  [IsScalarTower k (B ⊗[k] Bᵐᵒᵖ) X]
  [AddCommGroup Y] [Module (B ⊗[k] Bᵐᵒᵖ) Y] [Module k Y]
  [IsScalarTower k (B ⊗[k] Bᵐᵒᵖ) Y]
local notation "T" => B ⊗[k] Bᵐᵒᵖ
local notation "π" => Bar.pair (B ⊗[k] Bᵐᵒᵖ) k

omit [IsScalarTower k (B ⊗[k] Bᵐᵒᵖ) X] in
theorem pair_act (u : B) (x : X) (q : both k S) :
    π u (act k S B q x) = collapse k S q • π u x := by
  unfold act
  rw [← pair_balance,Submonoid.smul_def,← pair_smul]
  congr 1
  change MulOpposite.op (outside k R B q.val) • u = Algebra.TensorProduct.lmul' k q.val • u
  obtain ⟨a,b,hq⟩ := q.property
  rw [hq,outside,Algebra.TensorProduct.map_tmul,Algebra.TensorProduct.lmul'_apply_tmul]
  change MulOpposite.op (algebraMap R B a ⊗ₜ[k] MulOpposite.op (algebraMap R B b)) • u =
    ((a:R) * (b:R)) • u
  rw [coeff_act,← Algebra.commutes,← Algebra.smul_def,← Algebra.smul_def,mul_smul,smul_comm]

omit [IsScalarTower k (B ⊗[k] Bᵐᵒᵖ) X] in
theorem pair_add (u : B) (x y : X) : π u (x+y) = π u x + π u y := by
  unfold Bar.pair
  rw [TensorProduct.tmul_add,map_add]

omit [IsScalarTower k (B ⊗[k] Bᵐᵒᵖ) X] in
theorem pair_frac_exists (u : B) :
    ∃ f : At k S B X → LocalizedModule S (Tens k T B X),
      ∀ x q, f (frac k S B x q) = LocalizedModule.mk (π u x) (collapse k S q) := by
  have h (z : At k S B X) : ∃ x q, z = frac k S B x q := by
    induction z using casesFrac k S B with
    | h x q => exact ⟨x,q,rfl⟩
  choose x q eq using h
  refine ⟨fun z => LocalizedModule.mk (π u (x z)) (collapse k S (q z)),?_⟩
  intro y p
  obtain ⟨t,ht⟩ := (frac_eq k S B _ _ _ _).mp (eq (frac k S B y p)).symm
  rw [LocalizedModule.mk_eq]
  refine ⟨collapse k S t,?_⟩
  simpa only [pair_act] using congrArg (π u) ht

variable (X) in
def pairFrac (u : B) : At k S B X → LocalizedModule S (Tens k T B X) :=
  (pair_frac_exists k S B (X:=X) u).choose

omit [IsScalarTower k (B ⊗[k] Bᵐᵒᵖ) X] in
theorem pairFrac_mk (u : B) (x : X) (q : both k S) :
    pairFrac k S B X u (frac k S B x q) = LocalizedModule.mk (π u x) (collapse k S q) :=
  (pair_frac_exists k S B (X:=X) u).choose_spec _ _

variable (X) in
def bilinear : B →ₗ[k] At k S B X →ₗ[k] LocalizedModule S (Tens k T B X) :=
  LinearMap.mk₂ k (pairFrac k S B X)
    (by
      intro u v z
      induction z using casesFrac k S B with
      | h x p =>
        rw [pairFrac_mk,pairFrac_mk,pairFrac_mk,← frac_add_same]
        unfold Bar.pair
        rw [TensorProduct.add_tmul,map_add])
    (by
      intro c u z
      induction z using casesFrac k S B with
      | h x p => rw [pairFrac_mk,pairFrac_mk,LocalizedModule.smul'_mk,pair_smul])
    (by
      intro u z w
      induction z using casesFrac k S B with
      | h x p =>
        induction w using casesFrac k S B with
        | h y q =>
          rw [add_frac,pairFrac_mk,pairFrac_mk,pairFrac_mk,pair_add,pair_act,pair_act,
            map_mul,LocalizedModule.mk_add_mk])
    (by
      intro c u z
      induction z using casesFrac k S B with
      | h x p =>
        rw [ksmul_frac,pairFrac_mk,pairFrac_mk,LocalizedModule.smul'_mk]
        unfold Bar.pair
        rw [← TensorProduct.smul_tmul,← smul_tmul',map_smul])

variable (X) in
/-- Balancing commutes with the map from the twice localized resolution
to the ordinary localization of the coefficient complex. -/
def balance : Tens k T B (At k S B X) →ₗ[k] LocalizedModule S (Tens k T B X) :=
  (bal k T B (At k S B X)).liftQ (TensorProduct.lift (bilinear k S B X)) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,t,z,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,TensorProduct.lift.tmul,
      TensorProduct.lift.tmul,sub_eq_zero]
    change pairFrac k S B X (MulOpposite.op t • u) z = pairFrac k S B X u (t • z)
    induction z using casesFrac k S B with
    | h x p => rw [smul_frac,pairFrac_mk,pairFrac_mk,pair_balance])

theorem balance_pure (u : B) (x : X) (p : both k S) :
    balance k S B X (π u (frac k S B x p)) =
      LocalizedModule.mk (π u x) (collapse k S p) := by
  unfold balance Bar.pair
  rw [Submodule.mkQ_apply, Submodule.liftQ_apply,TensorProduct.lift.tmul]
  exact pairFrac_mk k S B u x p

/-- This naturality is used for both differentials and for insertion. -/
theorem balance_natural (f : X →ₗ[T] Y) (z : Tens k T B (At k S B X)) :
    balance k S B Y (tens k B (loc k S B f) z) =
      LocalizedModule.map S (tensR k R B f) (balance k S B X z) := by
  induction z using Submodule.Quotient.induction_on with
  | H z =>
    let q := (bal k T B (At k S B X)).mkQ
    change balance k S B Y (tens k B (loc k S B f) (q z)) =
      LocalizedModule.map S (tensR k R B f) (balance k S B X (q z))
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add,ha,hb]
    | tmul u w =>
      induction w using casesFrac k S B with
      | h x p =>
        have e : tens k B (loc k S B f) (π u (frac k S B x p)) = π u (frac k S B (f x) p) := by
          unfold Bar.pair
          rw [tens_pure,loc_frac]
        change balance k S B Y (tens k B (loc k S B f) (π u (frac k S B x p))) =
          LocalizedModule.map S (tensR k R B f) (balance k S B X (π u (frac k S B x p)))
        rw [e,balance_pure,balance_pure,LocalizedModule.map_mk]
        exact congrArg (fun t => LocalizedModule.mk t (collapse k S p)) (tens_pure f u x).symm

theorem balance_unit (z : Tens k T B X) :
    balance k S B X (tens k B (atDen k S B X 1) z) = LocalizedModule.mk z 1 := by
  induction z using Submodule.Quotient.induction_on with
  | H z =>
    let q := (bal k T B X).mkQ
    change balance k S B X (tens k B (atDen k S B X 1) (q z)) = LocalizedModule.mk (q z) 1
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add,map_add,map_add,ha,hb,frac_add_same]
    | tmul u x =>
      unfold q
      rw [tens_pure]
      change balance k S B X (π u (frac k S B x 1)) = _
      rw [balance_pure,map_one]
      rfl

end Divisibility.InvariantHomology.Outside
