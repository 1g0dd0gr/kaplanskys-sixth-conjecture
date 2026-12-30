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

public import LeanK6.TensorNorms.SimpleObjects.Family
public import LeanK6.Divisibility.TensorProducts.CoverSum

/-! # Identifying arbitrary atoms with finite sums of the chosen simples -/
@[expose] public section
noncomputable section
namespace LeanK6.AllWords
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField
open LeanK6.TraceBounds.External LeanK6.Simple
open LeanK6.Flag.TensorSlots

set_option maxHeartbeats 650000
set_option maxRecDepth 5000
variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {t : Table ι}
  {x : Slot ι → K} {n : ℕ} {U V : Fin n → Letter.{0} t x} {X : Letter.{0} t x}

/-- Inclusions and projections of a specified finite biproduct. -/
structure Assembly (X : Letter.{0} t x) (U : Fin n → Letter.{0} t x) where
  inc : ∀ i, Matrix X.V (U i).V K
  proj : ∀ i, Matrix (U i).V X.V K
  hi : ∀ i, inc i ∈ Maps (U i) X
  hp : ∀ i, proj i ∈ Maps X (U i)
  same : ∀ i, proj i * inc i = 1
  off : ∀ i j, j ≠ i → proj i * inc j = 0
  total : ∑ i, inc i * proj i = 1

namespace Assembly
variable (P : Assembly X U)

def out := ∑ i, insertCell U i * P.proj i
def back := ∑ i, P.inc i * removeCell U i

omit [DecidableEq ι] in
theorem out_inc (i : Fin n) : P.out * P.inc i = insertCell U i := by
  rw [out,Matrix.sum_mul,Fintype.sum_eq_single i]
  · rw [Matrix.mul_assoc,P.same,Matrix.mul_one]
  · intro j h
    rw [Matrix.mul_assoc,P.off j i (Ne.symm h),Matrix.mul_zero]

omit [DecidableEq ι] in
theorem proj_back (i : Fin n) : P.proj i * P.back = removeCell U i := by
  rw [back,Matrix.mul_sum,Fintype.sum_eq_single i]
  · rw [← Matrix.mul_assoc,P.same,Matrix.one_mul]
  · intro j h
    rw [← Matrix.mul_assoc,P.off i j h,Matrix.zero_mul]

theorem back_inc (i : Fin n) : P.back * insertCell U i = P.inc i := by
  rw [back,Matrix.sum_mul,Fintype.sum_eq_single i]
  · rw [Matrix.mul_assoc,Site.cell_same,Matrix.mul_one]
  · intro j h
    rw [Matrix.mul_assoc,Site.cell_diff U j i (Ne.symm h),Matrix.mul_zero]

def iso : Iso X (State.sumWord U) where
  f := P.out
  g := P.back
  hf := (Maps _ _).sum_mem fun i _ => Maps.comp (insert_maps U i) (P.hp i)
  hg := (Maps _ _).sum_mem fun i _ => Maps.comp (P.hi i) (remove_maps U i)
  fg := by
    rw [back,Matrix.mul_sum]
    simp only [← Matrix.mul_assoc,out_inc,cells_total]
  gf := by
    rw [out,Matrix.mul_sum]
    simp only [← Matrix.mul_assoc,back_inc,P.total]

/-- Transport the canonical biproduct by the given component isomorphisms. -/
def reindex (e : ∀ i, Iso (U i) (V i)) : Assembly (State.sumWord U) V where
  inc i := insertCell U i * (e i).g
  proj i := (e i).f * removeCell U i
  hi i := Maps.comp (insert_maps U i) (e i).hg
  hp i := Maps.comp (e i).hf (remove_maps U i)
  same i := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (removeCell U i),Site.cell_same,
      Matrix.one_mul,(e i).fg]
  off i j h := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (removeCell U i),Site.cell_diff U i j h,
      Matrix.zero_mul,Matrix.mul_zero]
  total := by
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc (e _).g,(e _).gf,Matrix.one_mul,cells_total]

variable {S : Type} [Fintype S] {L : S → Letter.{0} t x}

/-- Enumerate all simple summands, including repetitions, by a single Fin. -/
def atoms (A : Family L) (D : Decomp L X) (e : Fin n ≃ Σ a, Fin (D.n a)) :
    Assembly X (fun i => L (e i).1) where
  inc i := D.u (e i).1 (e i).2
  proj i := D.p (e i).1 (e i).2
  hi _ := D.hu _ _
  hp _ := D.hp _ _
  same i := by simp only [D.dual,ite_true]
  off i j h := by
    have ne : e j ≠ e i := fun he => h (e.injective he)
    generalize e i = a, e j = c at ne ⊢
    rcases a with ⟨a,k⟩
    rcases c with ⟨c,l⟩
    by_cases hac : a = c
    · subst c
      have hkl : k ≠ l := fun g => ne (congrArg (Sigma.mk a) g.symm)
      simp only [D.dual,ite_eq_right hkl]
    · exact D.disjoint A _ _ hac k l
  total := by
    have z := e.sum_comp (fun j => D.u j.1 j.2 * D.p j.1 j.2)
    rw [Fintype.sum_sigma] at z
    exact z.trans D.complete

end Assembly
end LeanK6.AllWords
