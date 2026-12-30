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

public import LeanK6.InvariantTensors.FusionRules.Trees
public import LeanK6.InvariantTensors.FusionRules.Coefficients

/-! # Associator coefficients of a concrete trivalent basis -/
@[expose] public section
noncomputable section
namespace LeanK6.Fusion
open LeanK6.Rigidity Matrix
open scoped Kronecker

theorem sandwich {A B V k : Type*} [Field k] [Fintype A] [Fintype B] (e : A ≃ B)
    (Q : Matrix V A k) (L : Matrix A V k) (Y : Matrix B B k) :
    Q.submatrix id e.symm * Y * L.submatrix e.symm id =
      Q * Y.submatrix e e * L := by
  calc
    _ = Q.submatrix id e.symm * (Y.submatrix e e).submatrix e.symm e.symm *
        L.submatrix e.symm id := by
      simp only [submatrix_submatrix,Equiv.self_comp_symm,submatrix_id_id]
    _ = _ := by rw [submatrix_mul_equiv,submatrix_mul_equiv,submatrix_id_id]

namespace Trivalent
variable {S k : Type} [Fintype S] [DecidableEq S] {F : Rules S} {V : S → Type}
    [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)] [Field k] (T : Trivalent F V k)

/-- A coefficient matrix gives the associator in these bases precisely
when it expands the first tree in the second, with the stated dual coefficients. -/
structure Fits (M : F.Associator k) : Prop where
  left : ∀ a b c d i, T.L a b c d i = ∑ j, M.m a b c d j i • T.R a b c d j
  dual : ∀ a b c d i j, T.Q a b c d i * T.R a b c d j = M.inv a b c d i j • 1

theorem fits_of_schur (M : F.Associator k)
    (hm : ∀ a b c d j i, T.P a b c d j * T.L a b c d i = M.m a b c d j i • 1)
    (hn : ∀ a b c d i j, T.Q a b c d i * T.R a b c d j = M.inv a b c d i j • 1)
    (hz : ∀ a b c d d', d ≠ d' → ∀ j i, T.P a b c d j * T.L a b c d' i = 0) :
    T.Fits M := by
  refine ⟨fun a b c d i => ?_,hn⟩
  calc
    T.L a b c d i = (∑ e, ∑ r, T.R a b c e r * T.P a b c e r) * T.L a b c d i := by
      rw [T.Rcomplete,Matrix.one_mul]
    _ = _ := by
      rw [Matrix.sum_mul,Finset.sum_eq_single d]
      · simp only [Matrix.sum_mul,Matrix.mul_assoc,hm,Matrix.mul_smul,Matrix.mul_one]
      · intro e _ he
        simp only [Matrix.sum_mul,Matrix.mul_assoc,hz a b c e d he,Matrix.mul_zero,
          Finset.sum_const_zero]
      · simp

theorem leftInverse (M : F.Associator k) (h : T.Fits M) : F.LeftInverse M := by
  intro a b c d
  have : Nonempty (V d) := Fintype.card_pos_iff.mp ((T.card d).symm ▸ F.pos d)
  exact inverse_coefficients _ _ _ _ _ (h.left a b c d) (h.dual a b c d) (T.Ldual a b c d)

def cut (a b c e : S) (i j : Fin (F.n (a,b,e)))
    (Y : Matrix (V a × V b × V c) (V a × V b × V c) k) :=
  (T.p a b e i ⊗ₖ (1 : Matrix (V c) (V c) k)) * leftBracket Y *
    (T.u a b e j ⊗ₖ (1 : Matrix (V c) (V c) k))

theorem cut_entry (a b c d e : S) (i j : Fin (F.n (a,b,e))) (r : Fin (F.n (e,c,d)))
    (Y : Matrix (V a × V b × V c) (V a × V b × V c) k) :
    T.p e c d r * T.cut a b c e i j Y * T.u e c d r =
      T.Q a b c d ⟨e,i,r⟩ * Y * T.L a b c d ⟨e,j,r⟩ := by
  simp only [Q,L,cut,leftBracket]
  rw [sandwich]
  simp only [Matrix.mul_assoc]

theorem cut_trace (a b c e : S) (i j : Fin (F.n (a,b,e)))
    (Y : Matrix (V a × V b × V c) (V a × V b × V c) k) :
    trace (T.cut a b c e i j Y) = trace (T.p a b e i * third Y * T.u a b e j) := by
  rw [cut,← trace_second,second_right,second_left]
  rfl

end Trivalent
end LeanK6.Fusion
