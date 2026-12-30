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

public import LeanK6.InvariantTensors.InfinitesimalRigidity.Layer
public import LeanK6.InvariantTensors.Contractions.GaugeProduct

/-! # Entries of a mixed tensor on two-edge words -/
@[expose] public section
noncomputable section
namespace LeanK6.Structure
open LeanK6.Rigidity LeanK6.IntegralTensors.Orbit Matrix
open scoped Kronecker

variable {I S k : Type} [Field k] (n : I → ℕ)

def two (u v : I) :
    (Fin (n u) × Fin (n v)) ≃ WordIndex n [u,v] :=
  (piFinTwoEquiv (fun i : Fin 2 => Fin (n ([u,v].get i)))).symm

theorem word_two (u v : I) (X : Blocks n k) :
    (wordAction n [u,v] X).submatrix (two n u v) (two n u v) = X u ⊗ₖ X v := by
  ext ⟨i,j⟩ ⟨r,s⟩
  change (∏ t : Fin 2, X ([u,v].get t) (two n u v (i,j) t) (two n u v (r,s) t)) =
      X u i r * X v j s
  rw [Fin.prod_univ_two]
  rfl

theorem move_two (u v r s : I) (X Y : Blocks n k)
    (A : Matrix (WordIndex n [u,v]) (WordIndex n [r,s]) k) :
    (wordAction n [u,v] X * A * wordAction n [r,s] Y).submatrix
        (two n u v) (two n r s) =
      (X u ⊗ₖ X v) * A.submatrix (two n u v) (two n r s) * (Y r ⊗ₖ Y s) := by
  rw [← word_two,← word_two,submatrix_mul_equiv,submatrix_mul_equiv]

variable {B C D : S → Type} [DecidableEq S] [Fintype S]

def cell (A : Matrix (Σ i, B i) (Σ i, C i) k) (e f : S) :=
  A.submatrix (Sigma.mk e) (Sigma.mk f)

theorem cell_ext {A A' : Matrix (Σ i, B i) (Σ i, C i) k}
    (h : ∀ e f, cell A e f = cell A' e f) : A = A' := by
  ext ⟨e,i⟩ ⟨f,j⟩
  exact congrArg (fun X => X i j) (h e f)

theorem cell_mul_left [∀ i, Fintype (C i)] (X : ∀ i, Matrix (B i) (C i) k)
    (A : Matrix (Σ i, C i) (Σ i, D i) k) (e f : S) :
    cell (blockDiagonal' X * A) e f = X e * cell A e f := by
  ext i j
  simp only [cell,submatrix_apply,Matrix.mul_apply,Fintype.sum_sigma]
  rw [Finset.sum_eq_single e]
  · simp only [blockDiagonal'_apply_eq]
  · intro g _ hg
    simp only [blockDiagonal'_apply_ne _ _ _ (Ne.symm hg),zero_mul,Finset.sum_const_zero]
  · simp

theorem cell_mul_right [∀ i, Fintype (C i)] (A : Matrix (Σ i, B i) (Σ i, C i) k)
    (Y : ∀ i, Matrix (C i) (D i) k) (e f : S) :
    cell (A * blockDiagonal' Y) e f = cell A e f * Y f := by
  ext i j
  simp only [cell,submatrix_apply,Matrix.mul_apply,Fintype.sum_sigma]
  rw [Finset.sum_eq_single f]
  · simp only [blockDiagonal'_apply_eq]
  · intro g _ hg
    simp only [blockDiagonal'_apply_ne _ _ _ hg,mul_zero,Finset.sum_const_zero]
  · simp

theorem cell_action (u v r s : S → I) (X Y : Blocks n k)
    (A : Matrix (Branch n u v) (Branch n r s) k) (e f : S) :
    cell (action n u v X * A * action n r s Y) e f =
      (X (u e) ⊗ₖ X (v e)) * cell A e f * (Y (r f) ⊗ₖ Y (s f)) := by
  rw [Rigidity.action,Rigidity.action,cell_mul_right,cell_mul_left]

end LeanK6.Structure
