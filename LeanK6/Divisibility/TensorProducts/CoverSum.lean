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

public import LeanK6.Divisibility.TensorProducts.Atom
public import LeanK6.Divisibility.TensorProducts.Allows
public import LeanK6.TensorNorms.Filtrations.Cells

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.TraceBounds.External
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open scoped Kronecker
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

section Cells
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
    {t : Table J} {x : Slot J → K} {n : ℕ} (U : Fin n → Letter.{0} t x)

def cellsIn (i : Fin n) : Matrix (Σ j, (U j).V) (U i).V K := insertCell U i
def cellsOut (i : Fin n) : Matrix (U i).V (Σ j, (U j).V) K := removeCell U i

omit [DecidableEq J] in
theorem cell_mul_block (i : Fin n) (A : ∀ i, Matrix (U i).V (U i).V K) :
    cellsIn U i * A i = Matrix.blockDiagonal' A * cellsIn U i := by
  ext ⟨j,a⟩ b
  by_cases h : j = i
  · subst j
    simp [cellsIn,insertCell,Matrix.mul_apply,Matrix.blockDiagonal'_apply]
  · simp [cellsIn,insertCell,Matrix.mul_apply,Matrix.blockDiagonal'_apply,h]

omit [DecidableEq J] in
theorem block_mul_cell (i : Fin n) (A : ∀ i, Matrix (U i).V (U i).V K) :
    cellsOut U i * Matrix.blockDiagonal' A = A i * cellsOut U i := by
  ext a ⟨j,b⟩
  calc
    _ = Matrix.blockDiagonal' A ⟨i,a⟩ ⟨j,b⟩ := by
      simp [cellsOut,removeCell,insertCell,Matrix.mul_apply]
    _ = _ := by
      by_cases h : j = i
      · subst j
        simp [cellsOut,removeCell,insertCell,Matrix.mul_apply]
      · simp [cellsOut,removeCell,insertCell,Matrix.mul_apply,Matrix.blockDiagonal'_apply,h,Ne.symm h]

omit [DecidableEq J] in
theorem insert_maps (i : Fin n) : insertCell U i ∈ Maps (U i) (LeanK6.Flag.TensorSlots.State.sumWord U) := by
  exact ⟨fun r => cell_mul_block U i (fun j => (U j).R.mat r),
    fun r => cell_mul_block U i (fun j => (U j).A.mat r)⟩

omit [DecidableEq J] in
theorem remove_maps (i : Fin n) : removeCell U i ∈ Maps (LeanK6.Flag.TensorSlots.State.sumWord U) (U i) := by
  exact ⟨fun r => block_mul_cell U i (fun j => (U j).R.mat r),
    fun r => block_mul_cell U i (fun j => (U j).A.mat r)⟩

omit [DecidableEq J] in
theorem cells_total :
    ∑ i, insertCell U i * removeCell U i = 1 := by
  ext p q
  simp only [Matrix.sum_apply,Matrix.mul_apply,insertCell,removeCell,Matrix.of_apply,
    Matrix.transpose_apply,Matrix.one_apply]
  by_cases h : p = q
  · subst q
    rcases p with ⟨j,a⟩
    rw [Fintype.sum_eq_single j]
    · rw [Fintype.sum_eq_single a]
      · simp
      · intro k hk
        have m : (⟨j,a⟩ : Σ i, (U i).V) ≠ ⟨j,k⟩ := by
          intro e
          exact hk ((eq_of_heq (Sigma.mk.inj e).2).symm)
        simp [m]
    · intro i hi
      apply Finset.sum_eq_zero
      intro b _
      have m : (⟨j,a⟩ : Σ i, (U i).V) ≠ ⟨i,b⟩ := fun e => hi (congrArg Sigma.fst e).symm
      simp [m]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro b _
    by_cases hp : p = ⟨i,b⟩
    · have hq : q ≠ ⟨i,b⟩ := fun hq => h (hp.trans hq.symm)
      simp [hp,hq]
    · simp [hp]

end Cells

section Cover
variable {K H ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {t : Table ι}
  [Ring H] [HopfAlgebra K H] {b : Basis ι K H} {hb : Fits b t}
  {hs : Function.Involutive (HopfAlgebra.antipode K (A := H))}
  {y : Slot (ι × ι) → K} {he : y = grid (read b) (cop (read b))}
variable {n : ℕ} {U : Fin n → Letter.{0} (times t t) y}
  (S : ∀ i, Cover hb hs he (U i))

namespace Cover

def sum : Cover hb hs he (LeanK6.Flag.TensorSlots.State.sumWord U) where
  I := Σ i, (S i).I
  tile a := (S a.1).tile a.2
  inc a := insertCell U a.1 * (S a.1).inc a.2
  proj a := (S a.1).proj a.2 * removeCell U a.1
  inc_mem a := Maps.comp (insert_maps U a.1) ((S a.1).inc_mem a.2)
  proj_mem a := Maps.comp ((S a.1).proj_mem a.2) (remove_maps U a.1)
  split := by
    rintro ⟨i,a⟩
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (removeCell U i),LeanK6.Flag.TensorSlots.Site.cell_same,
      Matrix.one_mul,(S i).split]
  off := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (removeCell U i)]
    by_cases e : j = i
    · subst j
      rw [LeanK6.Flag.TensorSlots.Site.cell_same,Matrix.one_mul,(S i).off a b (fun q => h (by subst b; rfl))]
    · rw [LeanK6.Flag.TensorSlots.Site.cell_diff U i j e,Matrix.zero_mul,Matrix.mul_zero]
  total := by
    rw [Fintype.sum_sigma]
    refine (Finset.sum_congr rfl (fun i _ => ?_)).trans (cells_total U)
    simp only [← Matrix.mul_assoc,← Matrix.sum_mul]
    simp only [Matrix.mul_assoc,← Matrix.mul_sum,(S i).total,Matrix.mul_one]

end Cover
end Cover

section Allows
open LeanK6.Ultra
variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι}
  [Ring H] [HopfAlgebra (Local p) H] {b : Basis ι (Local p) H} {hb : Fits b t}
  {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
  {y : Slot (ι × ι) → Local p} {he : y = grid (read b) (cop (read b))}
  {N : ℕ} (Q : Central b hb N) (hQ : Q.Ribbon hs)
  {n : ℕ} {U : Fin n → Letter.{0} (times t t) y}
  (S : ∀ i, Cover hb hs he (U i))

namespace Cover

include hQ in
theorem allows_insert (i : Fin n) : (S i).Allows Q (sum S) 0 (insertCell U i) := by
  classical
  rintro a ⟨j,c⟩
  change Admits Q _ _ _ (((S j).proj c * removeCell U j) * insertCell U i * (S i).inc a)
  rw [Matrix.mul_assoc ((S j).proj c)]
  by_cases h : i = j
  · subst j
    rw [LeanK6.Flag.TensorSlots.Site.cell_same,Matrix.mul_one]
    by_cases e : c = a
    · subst c
      rw [(S i).split]
      exact Admits.id hQ _
    · rw [(S i).off c a e]
      exact Admits.zero
  · rw [LeanK6.Flag.TensorSlots.Site.cell_diff U j i h,Matrix.mul_zero,Matrix.zero_mul]
    exact Admits.zero

include hQ in
theorem allows_remove (i : Fin n) : (sum S).Allows Q (S i) 0 (removeCell U i) := by
  classical
  rintro ⟨j,c⟩ a
  change Admits Q _ _ _ ((S i).proj a * removeCell U i * (insertCell U j * (S j).inc c))
  rw [Matrix.mul_assoc ((S i).proj a),← Matrix.mul_assoc (removeCell U i)]
  by_cases h : j = i
  · subst j
    rw [LeanK6.Flag.TensorSlots.Site.cell_same,Matrix.one_mul]
    by_cases e : a = c
    · subst c
      rw [(S i).split]
      exact Admits.id hQ _
    · rw [(S i).off a c e]
      exact Admits.zero
  · rw [LeanK6.Flag.TensorSlots.Site.cell_diff U i j h,Matrix.zero_mul,Matrix.mul_zero]
    exact Admits.zero

end Cover
end Allows




end LeanK6.TraceBounds.External
