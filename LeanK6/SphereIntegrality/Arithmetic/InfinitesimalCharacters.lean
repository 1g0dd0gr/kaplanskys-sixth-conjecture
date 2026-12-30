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

public import LeanK6.SphereIntegrality.Arithmetic.ParabolicCocycles

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Infinitesimal version of the determinant condition. For a group
generated modulo a finite group by torsion peripheral images, preserving
their power relations forces a first-order deformation to have fixed
determinant. This requires neither an irreducibility hypothesis nor a
vanishing statement about ordinary H¹. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems
open Module Constituent Crossing
set_option maxHeartbeats 530000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
variable {Γ : Type*} [Group Γ]

open Adjoint Cochain
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem additive_zero [CharZero K] (f : Γ → K) (hf : ∀ x y, f (x*y) = f x + f y)
    (s : Set Γ) (H : Subgroup Γ) [H.Normal] [Finite (Γ ⧸ H)]
    (gen : Subgroup.closure s = H) (h : ∀ t ∈ s, ∃ m : ℕ, 0 < m ∧ f (t^m) = 0) (g : Γ) :
    f g = 0 := by
  have ho : f 1 = 0 := by
    have eq := hf 1 1
    rw [one_mul] at eq
    exact add_left_cancel ((add_zero _).trans eq).symm
  have lin (x : Γ) (m : ℕ) : f (x^m) = (m : K) * f x := by
    induction m with
    | zero => simp [ho]
    | succ m ih => rw [pow_succ,hf,ih,Nat.cast_succ,add_mul,one_mul]
  have base (x : Γ) (hx : x ∈ H) : f x = 0 := by
    rw [← gen] at hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨m,hm,he⟩ := h x hx
      rw [lin] at he
      exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr hm.ne')
    | one => exact ho
    | mul x y _ _ h₁ h₂ => rw [hf,h₁,h₂,zero_add]
    | inv x _ ih =>
      have eq := hf x x⁻¹
      rw [mul_inv_cancel,ho,ih,zero_add] at eq
      exact eq.symm
  obtain ⟨m,hm,hp⟩ := (isOfFinOrder_of_finite (QuotientGroup.mk' H g)).exists_pow_eq_one
  rw [← map_pow] at hp
  have eq := base (g^m) ((QuotientGroup.eq_one_iff _).mp hp)
  rw [lin] at eq
  exact (mul_eq_zero.mp eq).resolve_left (Nat.cast_ne_zero.mpr hm.ne')

/-- The ε-coefficient of a deformation τ+ε b over the dual numbers. -/
def Differential (τ : Γ →* Module.End K V) (b : Γ → Module.End K V) : Prop :=
  ∀ g h, b (g*h) = b g * τ h + τ g * b h

variable (τ : Γ →* Module.End K V) (b : Γ → Module.End K V) (db : Differential τ b)
include db

theorem crossed (g h : Γ) :
    b (g*h)*τ (g*h)⁻¹ = b g*τ g⁻¹ + conjAction τ g (b h*τ h⁻¹) := by
  rw [db,mul_inv_rev,map_mul,add_mul,conj_apply]
  simp only [mul_assoc]
  rw [← mul_assoc (τ h),← map_mul,mul_inv_cancel,map_one,one_mul]

theorem differential_traceless [CharZero K] (s : Set Γ) (H : Subgroup Γ)
    [H.Normal] [Finite (Γ ⧸ H)] (gen : Subgroup.closure s = H)
    (per : ∀ t ∈ s, ∃ m : ℕ, 0 < m ∧ b (t^m) = 0) (g : Γ) :
    LinearMap.trace K V (b g * τ g⁻¹) = 0 := by
  refine additive_zero (fun x => LinearMap.trace K V (b x * τ x⁻¹)) ?_ s H gen ?_ g
  · intro x y
    rw [crossed τ b db,map_add,trace_conj]
  · intro t ht
    obtain ⟨m,hm,h⟩ := per t ht
    exact ⟨m,hm,by rw [h,zero_mul,map_zero]⟩

end LeanK6.PeriodMaps.Sphere.LocalSystems
