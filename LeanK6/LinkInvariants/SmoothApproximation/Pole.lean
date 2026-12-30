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

public import LeanK6.LinkInvariants.SmoothApproximation.Framing
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.LinkApprox
open Set Function Filter Topology Module
open scoped RealInnerProductSpace

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev E4 := EuclideanSpace ℝ (Fin 4)

structure SphereLink (C : Type*) extends C1Link C E4 where
  unit : ∀ i t, ‖curve i t‖ = 1

structure SphereFraming {C : Type*} (L : SphereLink C) extends Framing L.toC1Link where
  tangent : ∀ i t, ⟪L.curve i t, vector i t⟫ = 0

variable {C : Type*}

theorem missing_direction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Countable C] (f : C → ℝ → E) (hf : ∀ i, Differentiable ℝ (f i)) (hE : 2 < finrank ℝ E) :
    ∃ p : E, ‖p‖ = 1 ∧ ∀ i t, f i t ≠ p ∧ f i t ≠ -p := by
  let cone : C → ℝ × ℝ → E := fun i z => z.1 • f i z.2
  have hd (i : C) : Differentiable ℝ (cone i) :=
    differentiable_fst.smul ((hf i).comp differentiable_snd)
  let A : Set E := {0} ∪ ⋃ i, range (cone i)
  have hA : dimH A ≤ ↑(finrank ℝ (ℝ × ℝ)) := by
    unfold A
    rw [dimH_union, dimH_singleton, dimH_iUnion]
    exact max_le (by positivity) (iSup_le fun i => (hd i).dimH_range_le)
  have hlt : finrank ℝ (ℝ × ℝ) < finrank ℝ E := by
    simpa only [finrank_prod, finrank_self] using hE
  obtain ⟨z, hz⟩ := (dense_compl_of_dimH_lt_finrank (hA.trans_lt (Nat.cast_lt.mpr hlt))).nonempty
  have h₀ : z ≠ 0 := fun he => hz (Or.inl he)
  refine ⟨‖z‖⁻¹ • z, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h₀)]
  · intro i t
    constructor
    · intro he
      apply hz
      refine Or.inr (mem_iUnion.mpr ⟨i, (‖z‖, t), ?_⟩)
      change ‖z‖ • f i t = z
      rw [he, smul_inv_smul₀ (norm_ne_zero_iff.mpr h₀)]
    · intro he
      apply hz
      refine Or.inr (mem_iUnion.mpr ⟨i, (-‖z‖, t), ?_⟩)
      change -‖z‖ • f i t = z
      rw [he, neg_smul, smul_neg, neg_neg, smul_inv_smul₀ (norm_ne_zero_iff.mpr h₀)]

namespace SphereLink

theorem exists_pole [Countable C] (L : SphereLink C) :
    ∃ p : E4, ‖p‖ = 1 ∧ ∀ i t, L.curve i t ≠ p ∧ L.curve i t ≠ -p :=
  missing_direction L.curve (fun i => (L.smooth i).differentiable one_ne_zero)
    (by rw [finrank_euclideanSpace_fin]; decide)

theorem derivative_tangent (L : SphereLink C) (i : C) (t : ℝ) :
    ⟪L.curve i t, deriv (L.curve i) t⟫ = 0 := by
  have h := ((L.smooth i).differentiable one_ne_zero t).hasDerivAt.norm_sq
  have h₁ : (fun s => ‖L.curve i s‖ ^ 2) = fun _ => (1 : ℝ) := by
    funext s
    rw [L.unit, one_pow]
  rw [h₁] at h
  exact (mul_eq_zero.mp (h.unique (hasDerivAt_const _ _))).resolve_left (by norm_num)

end SphereLink

end LeanK6.Divisibility.LinkApprox
