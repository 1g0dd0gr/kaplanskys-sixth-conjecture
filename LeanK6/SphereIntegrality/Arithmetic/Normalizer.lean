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

public import LeanK6.SphereIntegrality.Arithmetic.Normalize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Boundedness of all powers of determinant-one normalizers. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

open Module Constituent.Extension
variable {G V : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [AddCommGroup V] [Module ℂ V] {p : ℕ} [Fact p.Prime] (σ : ℂ ≃+* PadicAlgCl p)
  (ρ : G →* End ℂ V) (c : Lisse σ ρ) (irr : Irreducible ρ) (A : MulAut G)
  (U : End ℂ V) (e : ∀ g v, U (ρ g v) = ρ (A g) (U v))

include c irr e
theorem normalizer_bound {a : ℂ} {v : V} (hv : U.HasEigenvector a v)
    (ha : ‖σ a‖ ≤ 1) (f : Dual ℂ V) (w : V) :
    ∃ M : ℝ, ∀ n : ℕ, ‖σ (f ((U^n) w))‖ ≤ M := by
  have t : w ∈ Submodule.span ℂ (Set.range fun g => ρ g v) := by
    rw [orbit_span ρ irr v hv.2]; trivial
  induction t using Submodule.span_induction with
  | mem w h =>
    obtain ⟨g,rfl⟩ := h
    obtain ⟨M,hM⟩ := isCompact_univ.bddAbove_image (c v f).norm.continuousOn
    refine ⟨M,fun n => ?_⟩
    have eq : (U^n) (ρ g v) = a^n • ρ ((A^n) g) v := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ',End.mul_apply,ih,map_smul,e,hv.apply_eq_smul,map_smul,smul_smul,
          pow_succ a,pow_succ' A,MulAut.mul_apply]
    rw [eq,map_smul,smul_eq_mul,map_mul,map_pow,norm_mul,norm_pow]
    refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ha)).trans ?_
    exact hM ⟨_,Set.mem_univ _,rfl⟩
  | zero => exact ⟨0,fun n => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    refine ⟨a+b,fun n => ?_⟩
    rw [map_add,map_add,map_add]
    exact (norm_add_le _ _).trans (add_le_add (ha n) (hb n))
  | smul a x _ hx =>
    obtain ⟨b,hb⟩ := hx
    refine ⟨‖σ a‖*b,fun n => ?_⟩
    rw [map_smul,map_smul,smul_eq_mul,map_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _)

theorem normalizer_eigen [FiniteDimensional ℂ V] [Nontrivial V]
    (d : LinearMap.det U = 1) (z : ℂ) (hz : U.HasEigenvalue z) : ‖σ z‖ ≤ 1 := by
  obtain ⟨a,he,ha⟩ := small_line σ U d
  obtain ⟨v,hv⟩ := he.exists_hasEigenvector
  obtain ⟨w,hw⟩ := hz.exists_hasEigenvector
  obtain ⟨f,hf⟩ := dual_vector (K := ℂ) w hw.2
  obtain ⟨M,hM⟩ := normalizer_bound σ ρ c irr A U e hv ha f w
  by_contra! h
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt M h
  have eq : (U^n) w = z^n • w := by
    clear hn
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',End.mul_apply,ih,map_smul,hw.apply_eq_smul,smul_smul,pow_succ]
  have h' := hM n
  rw [eq,map_smul,hf,smul_eq_mul,mul_one,map_pow,norm_pow] at h'
  exact hn.not_ge h'

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
