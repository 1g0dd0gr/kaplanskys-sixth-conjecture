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

public import LeanK6.Algebra.Double.Radical
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

set_option autoImplicit false

/-! §4.1. An element whose commutator is the identity on a nilpotent space
of an algebra modulo the square of the space. The commutator multiplies
the k-th power by k modulo the next power. Hence a trace vanishes on the
space, and the space is zero if the element is nilpotent. -/
noncomputable section
namespace LeanK6.PeriodMaps.Harmonic.Scaling

variable {B : Type*} [Ring B] [Algebra ℂ B] {N : Submodule ℂ B} {A : B}

theorem on_pow (h : ∀ n ∈ N, A*n-n*A-n ∈ N^2) (k : ℕ) :
    ∀ n ∈ N^k, A*n-n*A-(k:ℂ)•n ∈ N^(k+1) := by
  induction k with
  | zero =>
    intro n hn
    rw [pow_zero,Submodule.mem_one] at hn
    obtain ⟨c,rfl⟩ := hn
    rw [← Algebra.commutes,sub_self,Nat.cast_zero,zero_smul,sub_zero]
    exact Submodule.zero_mem _
  | succ k ih =>
    intro n hn
    rw [pow_succ] at hn
    induction hn using Submodule.mul_induction_on' with
    | mem_mul_mem x hx y hy =>
      have e : A*(x*y)-x*y*A-((k+1:ℕ):ℂ)•(x*y) =
          (A*x-x*A-(k:ℂ)•x)*y+x*(A*y-y*A-y) := by
        rw [Nat.cast_add,Nat.cast_one,add_smul,one_smul,sub_mul,sub_mul,mul_sub,mul_sub,
          smul_mul_assoc,mul_assoc,mul_assoc,mul_assoc]
        abel
      rw [e]
      refine Submodule.add_mem _ ?_ ?_
      · rw [pow_succ N (k+1)]
        exact Submodule.mul_mem_mul (ih x hx) hy
      · rw [show k+1+1 = k+2 from rfl,pow_add]
        exact Submodule.mul_mem_mul hx (h y hy)
    | add x _ y _ hx hy =>
      have e : A*(x+y)-(x+y)*A-((k+1:ℕ):ℂ)•(x+y) =
          (A*x-x*A-((k+1:ℕ):ℂ)•x)+(A*y-y*A-((k+1:ℕ):ℂ)•y) := by
        rw [mul_add,add_mul,smul_add]
        abel
      rw [e]
      exact Submodule.add_mem _ hx hy

theorem pow_of_le {K : ℕ} (hK : N^K = ⊥) {k : ℕ} (hk : K ≤ k) : N^k = ⊥ := by
  rw [← Nat.add_sub_cancel' hk,pow_add,hK,Submodule.bot_mul]

/-- A functional which kills the commutators with A kills the space. -/
theorem functional_zero (h : ∀ n ∈ N, A*n-n*A-n ∈ N^2) {K : ℕ} (hK : N^K = ⊥) (φ : B →ₗ[ℂ] ℂ)
    (hφ : ∀ x, φ (A*x-x*A) = 0) : ∀ n ∈ N, φ n = 0 := by
  have main : ∀ j k : ℕ, 1 ≤ k → K ≤ k+j → ∀ n ∈ N^k, φ n = 0 := by
    intro j
    induction j with
    | zero =>
      intro k _ hk n hn
      rw [Nat.add_zero] at hk
      rw [pow_of_le hK hk,Submodule.mem_bot] at hn
      rw [hn,map_zero]
    | succ j ih =>
      intro k hk hj n hn
      have := ih (k+1) (by omega) (by omega) _ (on_pow h k n hn)
      rw [map_sub,hφ,map_smul,zero_sub,neg_eq_zero,smul_eq_mul] at this
      exact (mul_eq_zero.mp this).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  intro n hn
  exact main K 1 le_rfl (by omega) n (by rwa [pow_one])

/-- The space is zero if the element is nilpotent. -/
theorem eq_bot (h : ∀ n ∈ N, A*n-n*A-n ∈ N^2) (hN : N*N ≤ N) {K : ℕ} (hK : N^K = ⊥)
    (hA : IsNilpotent A) : N = ⊥ := by
  let D : Module.End ℂ B := LinearMap.mulLeft ℂ A-LinearMap.mulRight ℂ A
  have hD : IsNilpotent D := by
    refine Commute.isNilpotent_sub (LinearMap.commute_mulLeft_right A A) ?_ ?_
    · obtain ⟨j,hj⟩ := hA
      exact ⟨j,by rw [LinearMap.pow_mulLeft,hj,LinearMap.mulLeft_zero_eq_zero]⟩
    · obtain ⟨j,hj⟩ := hA
      exact ⟨j,by rw [LinearMap.pow_mulRight,hj,LinearMap.mulRight_zero_eq_zero]⟩
  obtain ⟨J,hJ⟩ := hD
  have down : ∀ k : ℕ, 1 ≤ k → N^(k+1) ≤ N^k := by
    intro k hk
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [pow_succ,pow_succ,mul_assoc]
    exact mul_le_mul' le_rfl hN
  have step : ∀ k : ℕ, 1 ≤ k → ∀ n ∈ N^k, ∀ j : ℕ, (D^j) n-((k:ℂ)^j)•n ∈ N^(k+1) := by
    intro k hk n hn j
    induction j with
    | zero =>
      rw [pow_zero,pow_zero,one_smul,one_apply_eq_self,sub_self]
      exact Submodule.zero_mem _
    | succ j ih =>
      have e : (D^(j+1)) n-((k:ℂ)^(j+1))•n =
          D ((D^j) n-((k:ℂ)^j)•n)+((k:ℂ)^j)•(D n-(k:ℂ)•n) := by
        rw [pow_succ' D,mul_apply_eq_comp,map_sub,map_smul,smul_sub,smul_smul,pow_succ]
        abel
      rw [e]
      refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (on_pow h k n hn))
      have r := on_pow h (k+1) _ ih
      have := Submodule.add_mem _ (down (k+1) (by omega) r)
        (Submodule.smul_mem _ ((k+1:ℕ):ℂ) ih)
      rwa [sub_add_cancel] at this
  have up : ∀ k : ℕ, 1 ≤ k → N^k ≤ N^(k+1) := by
    intro k hk n hn
    have := step k hk n hn J
    rw [hJ,LinearMap.zero_apply,zero_sub] at this
    have ne : ((k:ℂ)^J) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
    have := Submodule.smul_mem _ (-((k:ℂ)^J)⁻¹) this
    rwa [neg_smul,smul_neg,neg_neg,smul_smul,inv_mul_cancel₀ ne,one_smul] at this
  have all : ∀ k : ℕ, N ≤ N^(k+1) := by
    intro k
    induction k with
    | zero => rw [zero_add,pow_one]
    | succ k ih => exact ih.trans (up (k+1) (by omega))
  exact le_bot_iff.mp ((all K).trans (pow_of_le hK (Nat.le_succ K)).le)

/-- An element is nilpotent if a functional which detects idempotents kills its multiples by its
polynomials. -/
theorem nilpotent_of_functional [FiniteDimensional ℂ B] (φ : B →ₗ[ℂ] ℂ)
    (idem : ∀ u : B, u*u = u → φ u = 0 → u = 0) (f : B)
    (hf : ∀ g ∈ Algebra.adjoin ℂ {f}, φ (g*f) = 0) : IsNilpotent f := by
  by_contra hn
  have mem : f ∈ Algebra.adjoin ℂ {f} := Algebra.subset_adjoin rfl
  have hn' : ¬IsNilpotent (⟨f,mem⟩ : Algebra.adjoin ℂ {f}) := fun q =>
    hn (q.map (Algebra.adjoin ℂ {f}).val)
  obtain ⟨u,hu,he⟩ := RegularTrace.idempotent_in_left_ideal ℂ _ hn'
  refine hu (Subtype.ext ?_)
  exact idem _ (congrArg Subtype.val he) (hf u u.property)
end LeanK6.PeriodMaps.Harmonic.Scaling
end
