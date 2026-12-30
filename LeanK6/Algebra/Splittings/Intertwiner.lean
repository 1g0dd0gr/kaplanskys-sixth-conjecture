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

public import LeanK6.Algebra.Splittings.Family
public import LeanK6.Algebra.Splittings.Action
public import LeanK6.TensorNorms.Filtrations.Natural

public section

/-! # Intertwiners from scalar blocks and Schur's lemma -/

noncomputable section
namespace LeanK6.Power.Half
open Matrix Module LeanK6.GroundField LeanK6.TraceBounds.Center
open scoped Kronecker

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    {t : Table ι} {x : Slot ι → K}
    {U V W Z : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [Fintype Z] [DecidableEq Z]

namespace Split
variable {n : ℕ} {d : Fin n → ℕ}

@[expose] def scalarUnit (K : Type*) [Field K] (d : Fin n → ℕ) (i : Fin n) :
    Action (matrixTable d) K (Fin (d i)) :=
  let e : SplitAlg K d ≃ₐ[K] SplitAlg K d := AlgEquiv.refl
  Double.Block.rep (splitBasis e) (split_fits e) (Pi.evalAlgHom K _ i)

theorem scalar_unit_app (a : BlockIx d) (i : Fin n) (r s : Fin (d i)) :
    (scalarUnit K d i).mat a r s = if a = ⟨i,r,s⟩ then 1 else 0 := by
  let e : SplitAlg K d ≃ₐ[K] SplitAlg K d := AlgEquiv.refl
  exact readBasis e a i r s

omit [Fintype ι] in
theorem simple_eq (u : ι → BlockIx d → K) (i : Fin n) (h : ι)
    (r s : Fin (d i)) : simple u i h r s = u h ⟨i,r,s⟩ := by
  change ∑ k, u h k * atomCoeff K k ⟨i,r⟩ ⟨i,s⟩ = _
  rw [Fintype.sum_eq_single ⟨i,r,s⟩]
  · simp [atomCoeff]
  · rintro ⟨j,a,b⟩ hj
    by_cases hi : j = i
    · subst j
      have h' : ¬ (r = a ∧ s = b) := by
        rintro ⟨rfl,rfl⟩
        exact hj rfl
      simp [atomCoeff,h']
    · simp [atomCoeff,Ne.symm hi]

omit [Fintype ι] in
theorem unit_eval (u : ι → BlockIx d → K) (i : Fin n) (h : ι) :
    (scalarUnit K d i).eval (u h) = simple u i h := by
  ext r s
  simp [Action.eval,Matrix.sum_apply,scalar_unit_app,simple_eq]

theorem unit_diag (i : Fin n) (r s : Fin (d i)) :
    (scalarUnit K d i).mat ⟨i,r,s⟩ = Matrix.single r s 1 := by
  ext k l
  simp [scalar_unit_app,Matrix.single]

theorem unit_off {i j : Fin n} (h : i ≠ j) (r s : Fin (d i)) :
    (scalarUnit K d j).mat ⟨i,r,s⟩ = 0 := by
  ext k l
  simp [scalar_unit_app,h]

variable [∀ i, NeZero (d i)]

theorem schur {i : Fin n} {f : Matrix (Fin (d i)) (Fin (d i)) K}
    (hf : f ∈ arrows (scalarUnit K d i) (scalarUnit K d i)) :
    f = f 0 0 • (1 : Matrix (Fin (d i)) (Fin (d i)) K) := by
  ext r s
  have h := hf ⟨i,s,0⟩
  rw [unit_diag] at h
  have h' := congrArg (fun M => M r 0) h
  by_cases e : r = s <;> simpa [Matrix.mul_apply,Matrix.single,Matrix.one_apply,eq_comm,e,Ne.symm] using h'

theorem schur_off {i j : Fin n} (hij : i ≠ j) {f : Matrix (Fin (d j)) (Fin (d i)) K}
    (hf : f ∈ arrows (scalarUnit K d i) (scalarUnit K d j)) :
    f = 0 := by
  ext r s
  have h := hf ⟨i,s,0⟩
  rw [unit_diag,unit_off hij,Matrix.zero_mul] at h
  have h' := congrArg (fun M => M r 0) h
  simpa [Matrix.mul_apply,Matrix.single] using h'

variable (R : Action (matrixTable d) K V) (D : ∀ a, Cut (R.pieces.E a))

theorem col_mem (b : Labels R D) : col R D b ∈ arrows (scalarUnit K d b.1) R := by
  intro j
  let u : BlockIx d → BlockIx d → K := fun i k => if i = k then 1 else 0
  have h := (LeanK6.TraceBounds.Center.equiv R D u j b).symm
  rw [← unit_eval] at h
  simpa [Action.eval,u,ite_smul] using h

omit [Fintype ι] in
theorem row_eval (u : ι → BlockIx d → K) (h : ι) (b : Labels R D) :
    row R D b * R.eval (u h) = simple u b.1 h * row R D b := by
  have htest (a : Labels R D) :
      row R D b * R.eval (u h) * col R D a =
        simple u b.1 h * row R D b * col R D a := by
    rw [Matrix.mul_assoc,LeanK6.TraceBounds.Center.equiv,← Matrix.mul_assoc,
      Matrix.mul_assoc (simple _ _ _)]
    by_cases he : b.1 = a.1
    · obtain ⟨i,l⟩ := b
      obtain ⟨j,m⟩ := a
      change i = j at he
      subst j
      rw [row_col]
      split <;> simp
    · rw [row_col_off R D b a he,Matrix.zero_mul,Matrix.mul_zero]
  have eq (f : Matrix (Fin (d b.1)) V K) :
      f = ∑ a : Labels R D, (f * col R D a) * row R D a := by
    simp only [Matrix.mul_assoc,← Matrix.mul_sum,total,Matrix.mul_one]
  exact (eq _).trans ((Finset.sum_congr rfl (fun a _ => by rw [htest])).trans (eq _).symm)

theorem row_mem (b : Labels R D) : row R D b ∈ arrows R (scalarUnit K d b.1) := by
  intro j
  let u : BlockIx d → BlockIx d → K := fun i k => if i = k then 1 else 0
  have h := row_eval R D u j b
  rw [← unit_eval] at h
  simpa [Action.eval,u,ite_smul] using h

end Split
end LeanK6.Power.Half
