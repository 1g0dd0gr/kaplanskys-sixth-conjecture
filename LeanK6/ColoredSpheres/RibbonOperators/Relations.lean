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

public import LeanK6.ColoredSpheres.RibbonOperators.Cancel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # Equivariant right relations and their coordinate projections -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]
namespace Tails
open LeanK6.PeriodMaps.InvariantIntegral
variable {A : Type*} [Ring A] [Algebra k A]

variable (ρ : J →ₐ[k] Module.End k A) (δ : A →ₐ[k] A) (W : Submodule k A)
variable {I : Type*} [Fintype I] (x : I → A) (s : Finset I)

def relations : Submodule k (I → A) where
  carrier := {b | (∀ i ∉ s, b i = 0) ∧ ∀ g, ∑ i, ρ g (x i) * b i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro b c hb hc
    refine ⟨fun i hi => ?_,fun g => ?_⟩
    · rw [Pi.add_apply,hb.1 i hi,hc.1 i hi,zero_add]
    · simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,hb.2 g,hc.2 g,zero_add]
  smul_mem' := by
    intro r b hb
    refine ⟨fun i hi => ?_,fun g => ?_⟩
    · rw [Pi.smul_apply,hb.1 i hi,smul_zero]
    · simp only [Pi.smul_apply,Algebra.mul_smul_comm,← Finset.smul_sum,hb.2 g,smul_zero]

def image (i : I) : Submodule k A := (relations ρ x s).map (LinearMap.proj i)

variable {ρ δ W x s} {b : I → A}

theorem rel_right (h : b ∈ relations ρ x s) (z : A) :
    (fun i => b i * z) ∈ relations ρ x s := by
  refine ⟨fun i hi => ?_,fun g => ?_⟩
  · simp only [h.1 i hi,zero_mul]
  · simp only [← mul_assoc,← Finset.sum_mul,h.2 g,zero_mul]

theorem rel_hopf (hm : MultActionCompat ρ) (hs : Function.Involutive (antipode k (A:=J)))
    (h : b ∈ relations ρ x s) (a : J) : (fun i => ρ a (b i)) ∈ relations ρ x s := by
  refine ⟨fun i hi => ?_,fun g => ?_⟩
  · simp only [h.1 i hi,map_zero]
  · simp only [mul_act hm hs (ℛ k a),← mul_apply_eq_comp,← map_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← map_sum,h.2,map_zero]

theorem rel_scale (hd : ∀ g z, δ (ρ g z) = ρ g (δ z))
    {d : I → ℕ} (hx : ∀ i, δ (x i) = (2:k)^d i • x i)
    (h : b ∈ relations ρ x s) :
    (fun i => (2:k)^d i • δ (b i)) ∈ relations ρ x s := by
  refine ⟨fun i hi => ?_,fun g => ?_⟩
  · simp only [h.1 i hi,map_zero,smul_zero]
  · have H := congrArg δ (h.2 g)
    simpa only [map_sum,map_zero,map_mul,hd,hx,map_smul,Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm] using H

theorem good_image [CharZero k] (G : Generated ρ δ W)
    (hs : Function.Involutive (antipode k (A:=J)))
    {d : I → ℕ} (hx : ∀ i, x i ∈ W ^ d i) (s : Finset I) (i : I) :
    Good ρ δ (image ρ x s i) := by
  constructor
  · rintro g _ ⟨b,h,rfl⟩
    exact ⟨_,rel_hopf G.compat hs h g,rfl⟩
  · rintro _ ⟨b,h,rfl⟩
    have H := rel_scale G.commute (d:=d) (x:=x) (fun j => G.power _ _ (hx j)) h
    have h₀ : (2:k)^d i ≠ 0 := pow_ne_zero _ (by norm_num)
    exact ⟨_,(relations ρ x s).smul_mem ((2:k)^d i)⁻¹ H,inv_smul_smul₀ h₀ _⟩
  · rintro _ ⟨b,h,rfl⟩ y
    exact ⟨_,rel_right h y,rfl⟩

end Tails
end LeanK6.ColoredSpheres.Braid


