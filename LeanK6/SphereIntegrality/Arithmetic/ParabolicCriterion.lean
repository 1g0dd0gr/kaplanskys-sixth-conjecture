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

public import LeanK6.SphereIntegrality.Arithmetic.TorsionDeformations

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Conversely, first-order rigidity for power-preserving deformations
implies vanishing of the parabolic kernel for the trace-zero action.
Together these give an algebraic test for the group-theoretic tangent
space occurring in the integrality criterion. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems
open Module Constituent Crossing
set_option maxHeartbeats 530000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
variable {Γ : Type*} [Group Γ]

open Adjoint Cochain
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Nontrivial V]
variable (τ : Γ →* Module.End K V) (s : Set Γ)

theorem parabolic_of_rigid
    (fin : ∀ i, (Set.range (τ.comp (meridian s i))).Finite) (rigid : TorsionRigid τ s) :
    Cochain.localKernel (Adjoint.adj τ) (axes (fun _ : s => 1) (meridian s)) = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  let p := Cochain.rep (Adjoint.adj τ) w
  change Cochain.cls p ∈ Cochain.localKernel p.T _ at hx
  have sees : Cochain.Sees s (axes (fun _ : s => 1) (meridian s)) := by
    intro t ht
    refine ⟨⟨⟨t,ht⟩,0⟩,Multiplicative.ofAdd 1,1,1,one_ne_zero,?_⟩
    change 1 * meridian s ⟨t,ht⟩ (axis 0 ^ (1 : ℤ)) * (1 : Γ)⁻¹ = t ^ 1
    rw [zpow_one,meridian_axis,one_mul,inv_one,mul_one,pow_one]
  have loc := Cochain.local_zero p _ s sees hx
  let b (g : Γ) := (p.b g).val * τ g
  have db : Differential τ b := by
    intro g h
    dsimp only [b]
    rw [p.cross, map_mul]
    change ((p.b g).val + τ g * (p.b h).val * τ g⁻¹) * _ = _
    simp only [add_mul,mul_assoc]
    rw [← mul_assoc (τ g⁻¹),← map_mul τ g⁻¹ g,inv_mul_cancel,map_one,one_mul]
  have hp (t : Γ) (ht : t ∈ s) : ∃ m : ℕ, 0 < m ∧ b (t ^ m) = 0 := by
    obtain ⟨m,hm,ho⟩ := (torsion τ s fin t ht).exists_pow_eq_one
    obtain ⟨l,hl,h⟩ := loc t ht
    have he : p.T (t ^ m) = 1 := (map_pow _ _ _).trans (adj_power τ _ _ ho)
    refine ⟨m,hm,?_⟩
    dsimp only [b]
    rw [p.ramified_twist t m l hl he h]
    exact zero_mul _
  obtain ⟨A,hA⟩ := rigid b db hp
  let S := traceSplit τ
  apply (class_zero p).mpr
  refine ⟨S.π A,?_⟩
  intro g
  have eq : S.i (p.b g) = A - conjAction τ g A := by
    have hi := congrArg (fun B => B * τ g⁻¹) (hA g)
    change (p.b g).val = A - τ g * A * τ g⁻¹
    simpa only [b,sub_mul,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one] using hi
  have he := congrArg S.π eq
  rw [S.retract,map_sub,S.proj] at he
  exact he

theorem iff_parabolic (H : Subgroup Γ) [H.Normal] [Finite (Γ ⧸ H)]
    (gen : Subgroup.closure s = H) (fin : ∀ i, (Set.range (τ.comp (meridian s i))).Finite) :
    TorsionRigid τ s ↔
      Cochain.localKernel (Adjoint.adj τ) (axes (fun _ : s => 1) (meridian s)) = ⊥ :=
  ⟨parabolic_of_rigid τ s fin,rigid_of_parabolic τ s H gen fin⟩

end LeanK6.PeriodMaps.Sphere.LocalSystems
