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

public import LeanK6.InvariantTensors.FusionRules.Coordinates
public import LeanK6.InvariantTensors.FusionRules.Insertions

/-! # Averaging for the concrete associator in every trivalent basis -/
@[expose] public section
noncomputable section
namespace LeanK6.Fusion.Trivalent
open LeanK6.Rigidity Matrix

variable {S k : Type} [Fintype S] [DecidableEq S] {F : Rules S} {V : S → Type}
    [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)] [Field k] (T : Trivalent F V k)
    (M : F.Associator k) (h : T.Fits M)

include h in
theorem cut_diff (X : Blocks F.n k) (a b c e : S)
    (i j : Fin (F.n (a,b,e))) :
    (∑ d, (F.d d : k) * ∑ r : Fin (F.n (e,c,d)),
      (M.inv a b c d * F.rightDiff X a b c d * M.m a b c d) ⟨e,i,r⟩ ⟨e,j,r⟩) =
    trace (T.p a b e i * third (T.operation X a b c) * T.u a b e j) := by
  rw [← T.cut_trace]
  have he := weighted_trace (n := fun d => F.n (e,c,d))
    (T.u e c) (T.p e c) (T.complete e c) (T.cut a b c e i j (T.operation X a b c))
    (fun d r => (M.inv a b c d * F.rightDiff X a b c d * M.m a b c d) ⟨e,i,r⟩ ⟨e,j,r⟩)
  simp only [T.card] at he
  apply he
  intro d r
  rw [T.cut_entry]
  exact transfer _ _ _ _ _ (h.left a b c d) (h.dual a b c d) _ _
    (T.operation_R X a b c d) _ _

variable [CharZero k]

include h in
theorem averaging : F.Averaging M := by
  intro X a b e i j
  unfold Rules.averageTrace
  let z := F.avg X a / F.d a + F.avg X b / F.d b
  calc
    _ = ∑ c, (F.d c : k) *
        trace (T.p a b e i * third (T.operation X a b c) * T.u a b e j) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← T.cut_diff M h X]
      simp only [Finset.mul_sum,mul_assoc]
    _ = trace (T.p a b e i * (∑ c, (F.d c : k) • third (T.operation X a b c)) *
        T.u a b e j) := by
      simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
        trace_sum,trace_smul,smul_eq_mul]
    _ = _ := by
      rw [T.average_operation,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,T.dual,
        trace_smul,smul_eq_mul]
      split
      · rw [trace_one,T.card,one_mul,mul_comm]
      · simp

end LeanK6.Fusion.Trivalent
