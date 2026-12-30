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

public import LeanK6.InvariantTensors.FusionRules.Family
public import LeanK6.InvariantTensors.InfinitesimalRigidity.Pointwise

/-! # Varying all trivalent bases, with composition-dual projections -/
@[expose] public section
noncomputable section
namespace LeanK6.Fusion
open Matrix LeanK6.Rigidity LeanK6.IntegralTensors.Orbit

variable {A B C I k : Type} [Field k]

theorem first_sum [Fintype C] (s : Finset I) (X : I → Matrix (C × A) (C × B) k) :
    first (∑ i ∈ s, X i) = ∑ i ∈ s, first (X i) := by
  ext i j
  simp only [first,of_apply,Matrix.sum_apply]
  rw [Finset.sum_comm]

theorem first_smul [Fintype C] (z : k) (M : Matrix (C × A) (C × B) k) :
    first (z • M) = z • first M := by
  ext i j
  simp only [first,of_apply,Matrix.smul_apply,Finset.smul_sum]

namespace Trivalent
variable {S : Type} [Fintype S] {F : Rules S} {V : S → Type}
    [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)] (T : Trivalent F V k)

def rebase (g : GaugeIndex F.n → k) (hg : IsGauge F.n g) : Trivalent F V k where
  card := T.card
  u a b c := cols (mats F.n g false (a,b,c)) (T.u a b c)
  p a b c := rows (mats F.n g true (a,b,c)) (T.p a b c)
  dual a b c := rows_cols_dual _ _ (hg (a,b,c) true) _ _ (T.dual a b c)
  disjoint a b c d h := rows_cols_disjoint _ _ _ _ (T.disjoint a b c d h)
  complete a b := by
    refine Eq.trans ?_ (T.complete a b)
    exact Finset.sum_congr rfl fun c _ => cols_resolution _ _ (hg (a,b,c) false) _ _
  rscalar a b c i j := by
    choose z hz using T.rscalar a b c
    simp only [cols,rows,Matrix.mul_sum,Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_smul,
        second_sum,second_smul,hz,smul_smul,← Finset.sum_smul]
    exact ⟨_,rfl⟩
  lscalar a b c i j := by
    choose z hz using T.lscalar a b c
    simp only [cols,rows,Matrix.mul_sum,Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_smul,
        first_sum,first_smul,hz,smul_smul,← Finset.sum_smul]
    exact ⟨_,rfl⟩
  lzero a b d c h i j := by
    simp only [cols,rows,Matrix.mul_sum,Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_smul,
      first_sum,first_smul,T.lzero _ _ _ _ h,smul_zero,Finset.sum_const_zero]

end Trivalent
end LeanK6.Fusion
