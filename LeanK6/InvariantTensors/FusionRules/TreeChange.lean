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

public import LeanK6.InvariantTensors.FusionRules.Channel
public import LeanK6.InvariantTensors.FusionRules.Rebase
public import LeanK6.InvariantTensors.FusionRules.Coordinates
public import LeanK6.InvariantTensors.InfinitesimalRigidity.Identity
public import LeanK6.InvariantTensors.OrbitClosure.Gauge

/-! # Re-expressing the two-vertex trees in the new bases -/
@[expose] public section
noncomputable section
namespace LeanK6.Fusion
open LeanK6.Rigidity Matrix LeanK6.IntegralTensors.Orbit
open scoped Kronecker

variable {S k : Type} [Fintype S] [DecidableEq S] [Field k]

theorem action_rows {L A B : Type} (n : L → ℕ) (u v : S → L) (X : Blocks n k)
    (Q : Branch n u v → Matrix A B k) (e : S) (i : Fin (n (u e))) (j : Fin (n (v e))) :
    rows (Rigidity.action n u v X) Q ⟨e,i,j⟩ =
      ∑ r, ∑ s, (X (u e) i r * X (v e) j s) • Q ⟨e,r,s⟩ := by
  unfold rows Rigidity.action
  rw [Fintype.sum_sigma,Finset.sum_eq_single e]
  · simp only [Fintype.sum_prod_type,blockDiagonal'_apply_eq,kronecker_apply]
  · intro f _ hf
    simp only [blockDiagonal'_apply_ne _ _ _ (Ne.symm hf),zero_smul,Finset.sum_const_zero]
  · simp

theorem reindex_sum {I A B C D : Type} (s : Finset I)
    (X : I → Matrix A B k) (u : C → A) (v : D → B) :
    (∑ i ∈ s, X i).submatrix u v = ∑ i ∈ s, (X i).submatrix u v := by
  ext i j
  simp only [Matrix.sum_apply,submatrix_apply]

namespace Trivalent
variable {F : Rules S} {V : S → Type} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
    (T : Trivalent F V k) (g : GaugeIndex F.n → k) (hg : IsGauge F.n g)

theorem rebase_L (a b c d : S) :
    (T.rebase g hg).L a b c d =
      cols (F.leftAct (Closure.flip F.n g) a b c d) (T.L a b c d) := by
  funext ⟨e,i,j⟩
  rw [cols,Rules.leftAct,action_apply]
  change _ = ∑ r, ∑ s, (mats F.n g false (a,b,e) r i * mats F.n g false (e,c,d) s j) • _
  simp only [L,rebase,cols,kronecker_sum_left,smul_kronecker,Matrix.sum_mul,Matrix.mul_sum,
    Matrix.smul_mul,Matrix.mul_smul,Finset.smul_sum,reindex_sum,smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [mul_comm]
  rfl

theorem rebase_R (a b c d : S) :
    (T.rebase g hg).R a b c d =
      cols (F.rightAct (Closure.flip F.n g) a b c d) (T.R a b c d) := by
  funext ⟨f,i,j⟩
  rw [cols,Rules.rightAct,action_apply]
  change _ = ∑ r, ∑ s, (mats F.n g false (b,c,f) r i * mats F.n g false (a,f,d) s j) • _
  simp only [R,rebase,cols,kronecker_sum_right,kronecker_smul,Matrix.sum_mul,Matrix.mul_sum,
    Matrix.smul_mul,Matrix.mul_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [mul_comm]

theorem rebase_Q (a b c d : S) :
    (T.rebase g hg).Q a b c d =
      rows (F.leftAct g a b c d) (T.Q a b c d) := by
  funext ⟨e,i,j⟩
  rw [Rules.leftAct,action_rows]
  simp only [Q,rebase,rows,kronecker_sum_left,smul_kronecker,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.smul_mul,Matrix.mul_smul,Finset.smul_sum,reindex_sum,smul_smul]
  rfl

end Trivalent
end LeanK6.Fusion
