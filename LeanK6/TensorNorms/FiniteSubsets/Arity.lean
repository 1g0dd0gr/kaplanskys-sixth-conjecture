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

public import LeanK6.InvariantTensors.StructureConstants.Components

/-! # Evaluation of the gauge action at each arity used in §5.2 -/
@[expose] public section
noncomputable section
namespace LeanK6.Exhaust
open LeanK6.Structure LeanK6.Rigidity LeanK6.IntegralTensors.Orbit Matrix
open scoped Kronecker

variable {I K : Type} [Field K] (d : I → ℕ) (X Y : Blocks d K) (i j l : I)

def nilIndex : WordIndex d [] := fun j => Fin.elim0 j

theorem empty_action : wordAction d [] X = 1 := by
  rw [← wordAction_one d []]
  ext
  simp [wordAction]

theorem act_nil_one (a : Fin (d l) → K) (z : Fin (d l)) :
    (wordAction d [l] X * Matrix.of (fun (x : WordIndex d [l]) (_ : WordIndex d []) => a (x 0)) * wordAction d [] Y)
      (single d l z) (nilIndex d) = ∑ w, X l z w * a w := by
  rw [empty_action,Matrix.mul_one,Matrix.mul_apply,← Equiv.sum_comp (single d l)]
  refine Finset.sum_congr rfl fun w _ => ?_
  exact congrArg (· * a w) (congrArg (fun M => M z w) (word_single d l X))

theorem act_two_one (a : Fin (d l) → Fin (d i) → Fin (d j) → K)
    (x : Fin (d i)) (y : Fin (d j)) (z : Fin (d l)) :
    (wordAction d [l] X * Matrix.of (fun (u : WordIndex d [l]) (v : WordIndex d [i,j]) => a (u 0) (v 0) (v 1)) *
      wordAction d [i,j] Y) (single d l z) (two d i j (x,y)) =
    ∑ r, ∑ s, (∑ w, X l z w * a w r s) * (Y i r x * Y j s y) := by
  rw [Matrix.mul_apply,← Equiv.sum_comp (two d i j),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  congr 1
  · rw [Matrix.mul_apply,← Equiv.sum_comp (single d l)]
    refine Finset.sum_congr rfl fun w _ => ?_
    exact congrArg (· * a w r s) (congrArg (fun M => M z w) (word_single d l X))
  · exact congrArg (fun M => M (r,s) (x,y)) (word_two d i j Y)

theorem act_two_nil (a : Fin (d i) → Fin (d j) → K) (x : Fin (d i)) (y : Fin (d j)) :
    (wordAction d [] X * Matrix.of (fun (_ : WordIndex d []) (v : WordIndex d [i,j]) => a (v 0) (v 1)) * wordAction d [i,j] Y)
      (nilIndex d) (two d i j (x,y)) =
    ∑ r, ∑ s, a r s * (Y i r x * Y j s y) := by
  rw [empty_action,Matrix.one_mul,Matrix.mul_apply,← Equiv.sum_comp (two d i j),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  exact congrArg (a r s * ·) (congrArg (fun M => M (r,s) (x,y)) (word_two d i j Y))

theorem act_nil_two (a : Fin (d i) → Fin (d j) → K) (x : Fin (d i)) (y : Fin (d j)) :
    (wordAction d [i,j] X * Matrix.of (fun (u : WordIndex d [i,j]) (_ : WordIndex d []) => a (u 0) (u 1)) * wordAction d [] Y)
      (two d i j (x,y)) (nilIndex d) =
    ∑ r, ∑ s, (X i x r * X j y s) * a r s := by
  rw [empty_action,Matrix.mul_one,Matrix.mul_apply,← Equiv.sum_comp (two d i j),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  exact congrArg (· * a r s) (congrArg (fun M => M (x,y) (r,s)) (word_two d i j X))

end LeanK6.Exhaust
