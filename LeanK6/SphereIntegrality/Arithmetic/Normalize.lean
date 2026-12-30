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

public import LeanK6.SphereIntegrality.Arithmetic.Orbit
public import LeanK6.SphereIntegrality.Arithmetic.OrbitSpan
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! For an irreducible compact image, a determinant-one normalizing
intertwiner has all eigenvalues of ℓ-adic absolute value at most one.
A non-expanding eigenline exists by the determinant condition. Its
translates generate the full vector space by irreducibility. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

open Module Constituent.Extension
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] [Nontrivial V] {p : ℕ} [Fact p.Prime] (σ : ℂ ≃+* PadicAlgCl p)

theorem normalize (ρ : G →* End ℂ V) (A : MulAut G)
    (e : V ≃ₗ[ℂ] V) (h : ∀ g v, e (ρ g v) = ρ (A g) (e v)) :
    ∃ U : (End ℂ V)ˣ, LinearMap.det U.val = 1 ∧ ∀ g v, U.val (ρ g v) = ρ (A g) (U.val v) := by
  let D := LinearMap.det e.toLinearMap
  have dn : D ≠ 0 := by
    rw [show D = _ from (LinearEquiv.coe_det e).symm]
    exact Units.ne_zero _
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq D⁻¹ (finrank_pos (R:=ℂ) (M:=V))
  let F := a • e.toLinearMap
  have hf : LinearMap.det F = 1 := by
    rw [LinearMap.det_smul,ha]
    exact inv_mul_cancel₀ dn
  obtain ⟨U,eU⟩ := (LinearMap.isUnit_iff_isUnit_det F).mpr (by rw [hf]; exact isUnit_one)
  refine ⟨U,eU.symm ▸ hf,?_⟩
  intro g v
  rw [eU]
  change a • e (ρ g v) = ρ (A g) (a • e v)
  rw [h,map_smul]

theorem large_prod (L : Multiset ℂ) (h : ∀ a ∈ L, 1 < ‖σ a‖) (n : L ≠ 0) :
    1 < ‖σ L.prod‖ := by
  induction L using Multiset.induction_on with
  | empty => exact (n rfl).elim
  | @cons a L ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    rw [Multiset.prod_cons,map_mul,norm_mul]
    by_cases hz : L = 0
    · simpa [hz] using ha
    exact one_lt_mul_of_lt_of_le ha (ih (fun b hb => h b (Multiset.mem_cons_of_mem hb)) hz).le

theorem small_line (U : End ℂ V) (d : LinearMap.det U = 1) :
    ∃ a, U.HasEigenvalue a ∧ ‖σ a‖ ≤ 1 := by
  have e : U.charpoly.roots.prod = 1 := by
    rw [← LinearMap.charpoly_toMatrix U (finBasis ℂ V),
      ← Matrix.det_eq_prod_roots_charpoly,LinearMap.det_toMatrix,d]
  have mem (a) : a ∈ U.charpoly.roots ↔ U.HasEigenvalue a := by
    rw [Polynomial.mem_roots U.charpoly_monic.ne_zero,End.hasEigenvalue_iff_isRoot_charpoly]
  obtain ⟨a,ha⟩ := End.exists_eigenvalue U
  by_contra! h
  have bad := large_prod σ U.charpoly.roots (fun x hx => h x ((mem x).mp hx))
    (by intro hz; have hh := (mem a).mpr ha; simp [hz] at hh)
  rw [e,map_one,norm_one] at bad
  exact lt_irrefl _ bad

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
