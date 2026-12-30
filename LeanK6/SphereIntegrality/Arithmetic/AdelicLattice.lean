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

public import LeanK6.SphereIntegrality.Arithmetic.Adelic
public import LeanK6.SphereIntegrality.Arithmetic.NumberField
public import LeanK6.SphereIntegrality.Arithmetic.PowerTraces
public import LeanK6.SphereIntegrality.Arithmetic.TraceLattice
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly

@[expose] public section

/-! # A trace criterion for a projective integral form

For a finitely generated group and an irreducible complex representation,
the following three tests are equivalent.

* Each individual group element has bounded positive power traces in
  every nonarchimedean realization. No common bound is needed.
* The ordinary character takes values in the algebraic integers.
* The entire representation descends to one finite projective module
  over the ring of integers of one number field.

The first implication also works for a reducible representation, and
applies to the trace on each simple invariant subspace separately.
-/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
open Module Constituent Constituent.Extension
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 5700
set_option synthInstance.maxHeartbeats 130000

variable {G : Type} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]

def PowerBound (τ : G →* End ℂ V) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (σ : ℂ ≃+* PadicAlgCl p) (g : G),
    ∃ b : ℝ, ∀ m : ℕ, 0 < m → ‖σ (LinearMap.trace ℂ V (τ (g ^ m)))‖ ≤ b

variable [FiniteDimensional ℂ V] {τ : G →* End ℂ V}

theorem PowerBound.integral (h : PowerBound τ) (g : G) {z : ℂ}
    (hz : (τ g).HasEigenvalue z) : IsIntegral ℤ z := by
  apply Puncture.Arithmetic.integral_of_padic Cardinal.mk_complex
  intro p hp σ
  obtain ⟨b,hb⟩ := h p σ g
  exact bound_eigen σ (τ g) b (fun m hm => by rw [← map_pow]; exact hb m hm) z hz

theorem PowerBound.unit (h : PowerBound τ) (g : G) {z : ℂ}
    (hz : (τ g).HasEigenvalue z) : z ≠ 0 ∧ IsIntegral ℤ z ∧ IsIntegral ℤ z⁻¹ := by
  obtain ⟨x,hx⟩ := hz.exists_hasEigenvector
  have e : z • τ g⁻¹ x = x := by
    rw [← map_smul, ← hx.apply_eq_smul, ← End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  have nz : z ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at e
    exact hx.2 e.symm
  refine ⟨nz, h.integral g hz, h.integral g⁻¹ ?_⟩
  refine End.hasEigenvalue_of_hasEigenvector (x := x) ⟨End.mem_eigenspace_iff.mpr ?_, hx.2⟩
  exact (inv_smul_eq_iff₀ nz).mpr e.symm |>.symm

theorem integral_trace_of_eigen (U : End ℂ V)
    (h : ∀ z, U.HasEigenvalue z → IsIntegral ℤ z) : IsIntegral ℤ (LinearMap.trace ℂ V U) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (finBasis ℂ V), Matrix.trace_eq_sum_roots_charpoly]
  apply IsIntegral.multiset_sum
  intro z hz
  apply h z
  have r := Polynomial.isRoot_of_mem_roots hz
  rwa [LinearMap.charpoly_toMatrix, ← End.hasEigenvalue_iff_isRoot_charpoly] at r

theorem PowerBound.trace (h : PowerBound τ) (g : G) :
    IsIntegral ℤ (LinearMap.trace ℂ V (τ g)) :=
  integral_trace_of_eigen (τ g) fun _ => h.integral g

theorem PowerBound.trace_simple (h : PowerBound τ) (w : Simple τ) (g : G) :
    IsIntegral ℤ (LinearMap.trace ℂ w.W (w.act g)) := by
  apply integral_trace_of_eigen
  intro z hz
  apply h.integral g
  obtain ⟨x,hx⟩ := hz.exists_hasEigenvector
  refine End.hasEigenvalue_of_hasEigenvector (x := x.val)
    ⟨End.mem_eigenspace_iff.mpr ?_, fun e => hx.2 (Subtype.ext e)⟩
  exact congrArg Subtype.val hx.apply_eq_smul

theorem powerBound_iff_integral_character :
    PowerBound τ ↔ ∀ g, IsIntegral ℤ (LinearMap.trace ℂ V (τ g)) := by
  refine ⟨PowerBound.trace, ?_⟩
  intro h p hp σ g
  exact ⟨1, fun m _ => norm_of_integral σ (h (g^m))⟩

theorem powerBound_of_form (h : Common.ProjectiveForm τ) : PowerBound τ :=
  powerBound_iff_integral_character.mpr fun g => (h.integer.stable τ g).trace

theorem projective_iff_powerBound [Group.FG G] [Nontrivial V] (irr : Irreducible τ) :
    Common.ProjectiveForm τ ↔ PowerBound τ :=
  ⟨powerBound_of_form, fun h => LeanK6.SphereModel.projective_of_integral_traces τ irr h.trace⟩

theorem PowerBound.form_on_simple [Group.FG G] (h : PowerBound τ) (w : Simple τ) :
    Common.ProjectiveForm w.act :=
  LeanK6.SphereModel.projective_of_integral_traces w.act
    (Constituent.Extension.Simple.act_irred w) (h.trace_simple w)

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
