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

public import LeanK6.Rigidity.HarmonicForms.Twice
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

set_option autoImplicit false

/-! §4.1. Finite families of vectors whose squares add up to a given
positive form, and the trace of a second derivative against it. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Module
open scoped RealInnerProductSpace

variable {W V : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The squares of the family add up to the form of `q`. -/
def Frame {κ : Type*} [Fintype κ] (q : W →L[ℝ] W) (ξ : κ → W) : Prop :=
  ∀ v, ∑ k, ⟪ξ k,v⟫ • ξ k = q v

theorem Frame.add {κ κ' : Type*} [Fintype κ] [Fintype κ'] {q q' : W →L[ℝ] W} {ξ : κ → W}
    {ξ' : κ' → W} (h : Frame q ξ) (h' : Frame q' ξ') : Frame (q+q') (Sum.elim ξ ξ') := fun v => by
  rw [Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) (h v) (h' v)

theorem frame_zero {κ : Type*} [Fintype κ] : Frame (0 : W →L[ℝ] W) (fun _ : κ => 0) := fun v => by
  simp

theorem frame_basis {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ W) :
    Frame (1 : W →L[ℝ] W) b := fun v => b.sum_repr' v

theorem Frame.scale {κ : Type*} [Fintype κ] {q : W →L[ℝ] W} {ξ : κ → W} (h : Frame q ξ) (c : ℝ) :
    Frame (c^2 • q) (fun k => c • ξ k) := fun v => by
  change _ = c^2 • q v
  rw [← h v,Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_smul_left,smul_smul,smul_smul]
  congr 1; ring

/-- A positive symmetric operator is a sum of squares. -/
theorem exists_frame {q : W →L[ℝ] W} (symm : ∀ v w, ⟪q v,w⟫ = ⟪v,q w⟫) (pos : ∀ v, 0 ≤ ⟪q v,v⟫) :
    ∃ ξ : Fin (finrank ℝ W) → W, Frame q ξ := by
  have hT : (q : W →ₗ[ℝ] W).IsSymmetric := symm
  set b := hT.eigenvectorBasis rfl
  set l := hT.eigenvalues rfl
  have eig : ∀ i, q (b i) = l i • b i := fun i => hT.apply_eigenvectorBasis rfl i
  have l0 : ∀ i, 0 ≤ l i := fun i => by
    have h := pos (b i)
    rwa [eig,real_inner_smul_left,real_inner_self_eq_norm_sq,b.norm_eq_one,one_pow,mul_one] at h
  refine ⟨fun i => √(l i) • b i,fun v => ?_⟩
  conv_rhs => rw [← b.sum_repr' v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left,map_smul,eig,smul_smul,smul_smul]
  congr 1
  rw [mul_right_comm,Real.mul_self_sqrt (l0 i),mul_comm]

/-- The trace against a frame. -/
theorem Frame.trace {κ κ' : Type*} [Fintype κ] [Fintype κ'] {q : W →L[ℝ] W} {ξ : κ → W}
    (h : Frame q ξ) (b : OrthonormalBasis κ' ℝ W) (B : W →L[ℝ] W →L[ℝ] V) :
    ∑ k, B (ξ k) (ξ k) = ∑ i, B (q (b i)) (b i) := by
  have e : ∀ i, B (q (b i)) (b i) = ∑ k, ⟪ξ k,b i⟫ • B (ξ k) (b i) := fun i => by
    rw [← h (b i)]
    change B.flip (b i) (∑ k, ⟪ξ k,b i⟫ • ξ k) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul]; rfl
  simp_rw [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_lhs => rw [show B (ξ k) (ξ k) = B (ξ k) (∑ i, ⟪b i,ξ k⟫ • b i) by rw [b.sum_repr' (ξ k)]]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,real_inner_comm]

theorem Frame.norm_sum {κ : Type*} [Fintype κ] {q : W →L[ℝ] W} {ξ : κ → W}
    (h : Frame q ξ) {c : ℝ} (hc : ∀ v, ⟪q v,v⟫ ≤ c*‖v‖^2) :
    ∑ k, ‖ξ k‖^2 ≤ finrank ℝ W*c := by
  have t : ∑ k, ⟪ξ k,ξ k⟫ = ∑ i, ⟪q (stdOrthonormalBasis ℝ W i),stdOrthonormalBasis ℝ W i⟫ :=
    h.trace (stdOrthonormalBasis ℝ W) (innerSL ℝ)
  simp only [real_inner_self_eq_norm_sq] at t
  rw [t]
  calc ∑ i, ⟪q (stdOrthonormalBasis ℝ W i),stdOrthonormalBasis ℝ W i⟫
      ≤ ∑ i : Fin (finrank ℝ W), c := Finset.sum_le_sum fun i _ => by
        have := hc (stdOrthonormalBasis ℝ W i)
        rwa [(stdOrthonormalBasis ℝ W).norm_eq_one,one_pow,mul_one] at this
    _ = _ := by simp

end LeanK6.PeriodMaps.Harmonic.Elliptic
end
