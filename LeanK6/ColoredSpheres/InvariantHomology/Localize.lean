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
The balanced tensor product after extending both outer copies and the
coefficient is a localization in the sense of mathlib, in every degree.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.PairLift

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

theorem collapse_first (p : S) : collapse k S (first k S p) = p := by
  apply Subtype.ext
  change Algebra.TensorProduct.lmul' k ((p:R) ⊗ₜ[k] (1:R)) = _
  rw [Algebra.TensorProduct.lmul'_apply_tmul,mul_one]

omit [Module k X] [IsScalarTower k (B ⊗[k] Bᵐᵒᵖ) X] in
theorem tens_unit (s : S) :
    Function.Bijective (fun z : Tens k L A (Space k S j X) => (s:R) • z) := by
  let a := outside k R A (first k S s).val
  let f : Space k S j X →ₗ[L] Space k S j X :=
    { toFun := (a • ·)
      map_add' := smul_add _
      map_smul' := by
        intro t x
        change a • t • x = t • a • x
        rw [← mul_smul,← mul_smul, central k A _ t] }
  let e := LinearEquiv.ofBijective f (outer_unit k S j (first k S s)).smul_bijective
  have h (z : Tens k L A (Space k S j X)) : tens k A f z = (s:R) • z := by
    induction z using pairs_induction k with
    | add x y hx hy => rw [map_add,hx,hy,smul_add]
    | pure u x =>
      rw [tens_pair]
      change π' u (outside k R A (first k S s).val • x) = _
      rw [← pair_balance,out_coeff,collapse_first,pair_smul]
  have hc : ∀ x, tens k A e.symm.toLinearMap ((s:R) • x) = x := by
    intro x
    rw [← h,← comp_apply,← tens_comp,
      show e.symm.toLinearMap.comp f = LinearMap.id from LinearMap.ext fun y => e.symm_apply_apply y,
      tens_id,id_apply]
  have hd : ∀ x, (s:R) • tens k A e.symm.toLinearMap x = x := by
    intro x
    rw [← h,← comp_apply,← tens_comp,
      show f.comp e.symm.toLinearMap = LinearMap.id from LinearMap.ext fun y => e.apply_symm_apply y,
      tens_id,id_apply]
  exact ⟨Function.LeftInverse.injective (g:=tens k A e.symm.toLinearMap) hc,
    Function.RightInverse.surjective (g:=tens k A e.symm.toLinearMap) hd⟩

variable (X) in
theorem localized_tensor : IsLocalizedModule S (induce k j (base k S j X)) where
  map_units s := (Module.End.isUnit_iff _).mpr (tens_unit k S j s)
  surj z := by
    induction z using pairs_induction k with
    | pure u x =>
      obtain ⟨⟨b,s⟩,hs⟩ := IsLocalizedModule.surj S j.toLinearMap u
      obtain ⟨p,y,hp⟩ := base_span k S j x
      change (s:R) • u = j b at hs
      refine ⟨(π b y,collapse k S p * s),?_⟩
      change ((collapse k S p:R) * (s:R)) • π' u x = _
      rw [mul_smul,← pair_smul,hs,← pair_smul,← out_coeff,pair_balance,hp,induce_pair]
    | add x y hx hy =>
      obtain ⟨⟨u,p⟩,hp⟩ := hx
      obtain ⟨⟨v,q⟩,hq⟩ := hy
      refine ⟨((q:R) • u + (p:R) • v,p*q),?_⟩
      change (p:R) • x = _ at hp
      change (q:R) • y = _ at hq
      change ((p:R)*(q:R)) • (x+y) = _
      rw [mul_smul,smul_add,smul_add,smul_comm (p:R) (q:R) x,hp,hq,map_add,map_smul,map_smul]
  exists_of_eq := by
    intro x y hxy
    have h := congrArg (descend k S j X) hxy
    rw [descend_induce,descend_induce,LocalizedModule.mk_eq] at h
    simpa only [one_smul] using h

variable (X) in
def tensorIso : LocalizedModule S (Tens k T B X) ≃ₗ[R] Tens k L A (Space k S j X) :=
  letI := localized_tensor k S j X
  IsLocalizedModule.iso S (induce k j (base k S j X))

theorem tensorIso_unit (x : Tens k T B X) :
    tensorIso k S j X (LocalizedModule.mk x 1) = induce k j (base k S j X) x :=
  letI := localized_tensor k S j X
  IsLocalizedModule.iso_mk_one _ _ x

theorem tensorIso_natural (f : X →ₗ[T] Y) (z : LocalizedModule S (Tens k T B X)) :
    tensR k R A (locL k S j f) (tensorIso k S j X z) =
    tensorIso k S j Y (LocalizedModule.map S (tensR k R B f) z) := by
  induction z using LocalizedModule.induction_on with
  | h x p =>
    apply (tens_unit k S j p).1
    have hc {M : Type v} [AddCommGroup M] [Module R M] (w : M) :
        (p:R) • LocalizedModule.mk w p = LocalizedModule.mk w (1:S) := by
      rw [LocalizedModule.smul'_mk]
      exact LocalizedModule.mk_cancel p w
    simp only [LocalizedModule.map_mk,← map_smul,hc,tensorIso_unit,induce_nat]

end Divisibility.InvariantHomology.Outside
