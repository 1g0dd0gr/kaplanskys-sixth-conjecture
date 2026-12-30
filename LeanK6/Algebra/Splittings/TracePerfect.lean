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

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import LeanK6.Algebra.Splittings.Units
public import LeanK6.TensorNorms.Filtrations.Natural

public section

/-!
# The ordinary trace is perfect on the full H-intertwiner spaces

For each diagonal matrix unit e_ss, project an arbitrary rectangular
matrix T to ∑_r e_rs T e_sr.  Pairing this projection with an intertwiner f
has trace d_i tr(T e_ss f). In particular vanishing against intertwiners
detects each individual block, without an extra assumption about trace
nondegeneracy, a bound on a change of basis, or chosen decompositions.
-/
noncomputable section
set_option maxHeartbeats 800000
namespace LeanK6.Power.Half.arrows
open LeanK6.GroundField Matrix Module

variable {K : Type*} [Field K] {n : ℕ} {d : Fin n → ℕ}
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (A : Action (matrixTable d) K V) (B : Action (matrixTable d) K W)

@[expose] def test (i : Fin n) (s : Fin (d i)) (T : Matrix W V K) : arrows A B := by
  refine ⟨∑ r : Fin (d i), B.mat ⟨i,r,s⟩ * T * A.mat ⟨i,s,r⟩,?_⟩
  rintro ⟨j,u,v⟩
  rw [Matrix.sum_mul,Matrix.mul_sum]
  by_cases he : i = j
  · subst j
    conv_lhs => enter [2,r]; rw [Matrix.mul_assoc,A.same]
    conv_rhs => enter [2,r]; rw [← Matrix.mul_assoc,← Matrix.mul_assoc,B.same]
    rw [Fintype.sum_eq_single u,Fintype.sum_eq_single v]
    · simp
    · intro r hr; simp [Ne.symm hr]
    · intro r hr; simp [hr]
  · conv_lhs => enter [2,r]; rw [Matrix.mul_assoc,A.diff _ _ he,Matrix.mul_zero]
    conv_rhs => enter [2,r]; rw [← Matrix.mul_assoc,← Matrix.mul_assoc,B.diff _ _ (Ne.symm he),
        Matrix.zero_mul,Matrix.zero_mul]

theorem test_trace (i : Fin n) (s : Fin (d i)) (T : Matrix W V K) (f : arrows B A) :
    Matrix.trace (f.val * (test A B i s T).val) =
      (d i : K) * Matrix.trace (T * (A.mat ⟨i,s,s⟩ * f.val)) := by
  have h (r : Fin (d i)) :
      Matrix.trace (f.val * (B.mat ⟨i,r,s⟩ * T * A.mat ⟨i,s,r⟩)) =
        Matrix.trace (T * (A.mat ⟨i,s,s⟩ * f.val)) := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,f.property,← Matrix.mul_assoc,
      Matrix.trace_mul_cycle,← Matrix.mul_assoc,A.same,ite_eq_left rfl,Matrix.trace_mul_comm,Matrix.mul_assoc]
  change Matrix.trace (f.val * (∑ r, B.mat ⟨i,r,s⟩ * T * A.mat ⟨i,s,r⟩)) = _
  rw [Matrix.mul_sum,Matrix.trace_sum]
  simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

@[expose] def traceForm : arrows B A →ₗ[K] Dual K (arrows A B) where
  toFun f :=
    { toFun := fun g => Matrix.trace (f.val * g.val)
      map_add' := by intro g h; simp [Matrix.mul_add]
      map_smul' := by intro c g; simp [Matrix.mul_smul] }
  map_add' := by intros; ext g; simp [Matrix.add_mul]
  map_smul' := by intros; ext g; simp [Matrix.smul_mul]

variable [CharZero K]

theorem traceForm_injective : Function.Injective (traceForm A B) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro f hf
  have vanish (i : Fin n) (s : Fin (d i)) : A.mat ⟨i,s,s⟩ * f.val = 0 := by
    apply Matrix.ext_iff_trace_mul_left.mpr
    intro T
    have h := LinearMap.congr_fun hf (test A B i s T)
    change Matrix.trace (f.val * (test A B i s T).val) = 0 at h
    rw [test_trace] at h
    rw [Matrix.mul_zero,Matrix.trace_zero]
    exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt s.isLt)))
  apply Subtype.ext
  change f.val = 0
  rw [← Matrix.one_mul f.val,← A.diag,Matrix.sum_mul]
  exact Finset.sum_eq_zero fun a _ => vanish a.1 a.2

theorem traceForm_finrank : finrank K (arrows B A) = finrank K (Dual K (arrows A B)) := by
  apply Nat.le_antisymm (LinearMap.finrank_le_finrank_of_injective (traceForm_injective A B))
  have h := LinearMap.finrank_le_finrank_of_injective (traceForm_injective B A)
  rw [Subspace.dual_finrank_eq] at *
  exact h

@[expose] def tracePerfect : arrows B A ≃ₗ[K] Dual K (arrows A B) :=
  LinearEquiv.ofBijective (traceForm A B)
    ⟨traceForm_injective A B,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (traceForm_finrank A B)).mp (traceForm_injective A B)⟩

theorem tracePerfect_apply (f : arrows B A) (g : arrows A B) :
    tracePerfect A B f g = Matrix.trace (f.val * g.val) := rfl

end LeanK6.Power.Half.arrows
