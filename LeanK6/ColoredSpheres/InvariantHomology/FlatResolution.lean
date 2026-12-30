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

public import LeanK6.ColoredSpheres.InvariantHomology.FlatLocal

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

attribute [local instance low] envModule wordModule
variable (k : Type u) {R B A : Type v} [Field k] [CommRing R] [Algebra k R]
  [Ring B] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
  [Ring A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
  (S : Submonoid R) (j : B →ₐ[R] A) [IsLocalizedModule S j.toLinearMap]
local notation "C" => R ⊗[k] R
local notation "P" => RelWord k R R
local notation "T" => B ⊗[k] Bᵐᵒᵖ
local notation "T'" => A ⊗[k] Aᵐᵒᵖ
local notation "Q" => RelWord k R B
local notation "Q'" => RelWord k R A
variable {D : Type v} [CommRing D] [Algebra k D] [Algebra R D]
  [IsScalarTower k R D] [IsLocalization S D]
local notation "C'" => D ⊗[k] D
local notation "η" => Algebra.ofId R D

omit [IsLocalizedModule S j.toLinearMap] in
theorem jointC_chain (n : ℕ) (x : T ⊗[C] (P (n+1))) :
    (centralD k R R n).lTensor T' ((jointC k j).rTensor (P (n+1)) x) =
      (jointC k j).rTensor (P n) ((centralD k R R n).lTensor T x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul t z => rw [rTensor_tmul,lTensor_tmul,lTensor_tmul,rTensor_tmul]

theorem jointC_tensor_localized (n : ℕ) :
    IsLocalizedModule (both k S) ((jointC k j).rTensor (P n)) := by
  let _ := jointC_localized k S j
  exact IsLocalizedModule.rTensor (R:=C) (N:=P n) C (both k S) (jointC k j)

variable [Algebra D A] [IsScalarTower k D A] [IsScalarTower R D A]
  {ι : Type*} [Fintype ι] (e : Basis ι D A)

include S e in
/-- Tensor the R-bar resolution with the local enveloping algebra over R ⊗ R. -/
theorem original_exact (n : ℕ) :
    Function.Exact ((centralD k R R (n+1)).lTensor T') ((centralD k R R n).lTensor T') := by
  let _ := env_flat_original k S e
  apply Module.Flat.lTensor_exact
  rw [LinearMap.exact_iff]
  apply SetLike.ext
  intro x
  exact SetLike.ext_iff.mp (exact_relative k (Basis.singleton Unit R) n).symm x

include j e in
theorem clear_original (n : ℕ) (z : T ⊗[C] (P (n+1)))
    (hz : (centralD k R R n).lTensor T z = 0) :
    ∃ p : both k S, (p:C) • z ∈ range ((centralD k R R (n+1)).lTensor T) := by
  have hx : (centralD k R R n).lTensor T' ((jointC k j).rTensor (P (n+1)) z) = 0 := by
    rw [jointC_chain,hz,map_zero]
  obtain ⟨x,hx'⟩ := (original_exact k S e n _).mp hx
  let _ := jointC_tensor_localized k S j (n+2)
  let _ := jointC_tensor_localized k S j (n+1)
  obtain ⟨⟨y,p⟩,hp⟩ :=
    IsLocalizedModule.surj (both k S) ((jointC k j).rTensor (P (n+2))) x
  change (p:C) • x = (jointC k j).rTensor (P (n+2)) y at hp
  have h : (jointC k j).rTensor (P (n+1)) ((centralD k R R (n+1)).lTensor T y) =
      (jointC k j).rTensor (P (n+1)) ((p:C) • z) := by
    rw [← jointC_chain,← hp,map_smul,hx',map_smul]
  obtain ⟨q,hq⟩ := (IsLocalizedModule.eq_iff_exists (both k S)
    ((jointC k j).rTensor (P (n+1)))).mp h
  exact ⟨q*p,(q:C) • y, by rw [map_smul,Submonoid.coe_mul,mul_smul]; exact hq⟩

include j e in
theorem outer_relative_exact (n : ℕ) :
    range (loc k S B (relD k R B (n+1))) = ker (loc k S B (relD k R B n)) := by
  refine exact_loc k S B _ _ (relRaw_zero₂ n) ?_
  intro x hx
  obtain ⟨z,rfl⟩ := (extension_bijective k R B (n+1)).2 x
  rw [extendBar_d] at hx
  have hh := (extension_bijective k R B n).1 (hx.trans (map_zero _).symm)
  obtain ⟨p,y,hy⟩ := clear_original k S j e n z hh
  refine ⟨p,extendBar k R B (n+2) y,?_⟩
  rw [extendBar_d,hy,map_smul]
  rfl

end Divisibility.InvariantHomology.Outside
