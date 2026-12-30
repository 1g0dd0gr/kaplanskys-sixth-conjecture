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

public import LeanK6.SphereIntegrality.Arithmetic.InfinitesimalCharacters

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! A stronger consequence of the parabolic condition on a group generated
up to finite index by the peripheral elements. First-order deformations
preserving finite-order relations are changes of basis. -/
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

def TorsionRigid : Prop :=
  ∀ b, Differential τ b → (∀ t ∈ s, ∃ m : ℕ, 0 < m ∧ b (t^m) = 0) →
    ∃ A, ∀ g, b g = A * τ g - τ g * A

theorem rigid_of_parabolic (H : Subgroup Γ) [H.Normal] [Finite (Γ ⧸ H)]
    (gen : Subgroup.closure s = H)
    (fin : ∀ i, (Set.range (τ.comp (meridian s i))).Finite)
    (rigid : Cochain.localKernel (Adjoint.adj τ) (axes (fun _ : s => 1) (meridian s)) = ⊥) :
    TorsionRigid τ s := by
  intro b db hp
  let p : Period K Γ (traceZero K V) := {
    T := Adjoint.adj τ
    b := fun g => ⟨b g * τ g⁻¹, LinearMap.mem_ker.mpr (differential_traceless τ b db s H gen hp g)⟩
    cross := fun g h => Subtype.ext (crossed τ b db g h) }
  have cl : Cochain.cls p ∈ Cochain.localKernel p.T (axes (fun _ : s => 1) (meridian s)) := by
    apply (Cochain.in_localKernel p _).mpr
    rintro ⟨t,j⟩
    obtain ⟨m,hm,ho⟩ := (torsion τ s fin t t.property).exists_pow_eq_one
    letI : NeZero m := ⟨hm.ne'⟩
    have h' : ∀ i, (p.pull (meridian s t)).T (axis i) ^ m = 1 := by
      intro i
      change Adjoint.adj τ (meridian s t (axis i)) ^ m = 1
      rw [meridian_axis]
      exact adj_power τ _ _ ho
    apply (p.pull (meridian s t)).principal_pull (zpowersHom _ (axis j))
    apply (principal_on_axes m _ h').mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨l,hl,q⟩ := hp t t.property
    refine ⟨l,hl.ne',0,?_⟩
    rw [map_zero,sub_zero]
    apply Subtype.ext
    change b (meridian s t (axis i ^ l)) * τ _ = 0
    rw [map_pow,meridian_axis,q,zero_mul]
  have zero : Cochain.cls p = 0 := (Submodule.eq_bot_iff _).mp rigid _ cl
  obtain ⟨A,hA⟩ := (class_zero p).mp zero
  refine ⟨A.val,?_⟩
  intro g
  have eq : b g * τ g⁻¹ = A.val - τ g * A.val * τ g⁻¹ := congrArg Subtype.val (hA g)
  have eq' := congrArg (fun B => B * τ g) eq
  simpa only [sub_mul,mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one] using eq'

omit [CharZero K] [FiniteDimensional K V] [Nontrivial V] in
theorem trace_zero (h : TorsionRigid τ s) (b : Γ → Module.End K V) (db : Differential τ b)
    (hp : ∀ t ∈ s, ∃ m : ℕ, 0 < m ∧ b (t^m) = 0) (g : Γ) :
    LinearMap.trace K V (b g) = 0 := by
  obtain ⟨A,he⟩ := h b db hp
  rw [he,map_sub,LinearMap.trace_mul_comm,sub_self]

end LeanK6.PeriodMaps.Sphere.LocalSystems
