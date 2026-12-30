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

public import LeanK6.TensorNorms.WordNorms.Turn

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Tensor, transpose and direct sums in the gauge group -/
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 4900
namespace LeanK6.Power.Half.Double
open LeanK6.GroundField LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open LeanK6.TraceBounds.Center
open scoped Kronecker

open LeanK6.Flag.TensorSlots
variable {K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H]
    [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι K H}
    {hb : Fits b t} {hs : Function.Involutive (HopfAlgebra.antipode K (A := H))}
    {U V W Z : Letter.{0} t (read b)}

namespace Maps
theorem transpose (hb : Fits b t) (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
    {f : Matrix V.V U.V K} (h : f ∈ Maps U V) :
    fᵀ ∈ Maps (State.contra b hb hs V) (State.contra b hb hs U) := by
  constructor
  · intro j
    change fᵀ * (LeanK6.TraceBounds.Center.dual b hb V.R).mat j =
      (LeanK6.TraceBounds.Center.dual b hb U.R).mat j * fᵀ
    rw [dual_entry,dual_entry,← Matrix.transpose_mul,← Matrix.transpose_mul]
    simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,h.1 _]
  · intro j
    simp only [State.contra,dualCo,← Matrix.transpose_mul,Matrix.sum_mul,Matrix.mul_sum,
      Matrix.smul_mul,Matrix.mul_smul,h.2 _]

theorem block {m : ℕ} {U V : Fin m → Letter.{0} t (read b)}
    {f : ∀ i, Matrix (V i).V (U i).V K} (h : ∀ i, f i ∈ Maps (U i) (V i)) :
    Matrix.blockDiagonal' f ∈ Maps (State.sumWord U) (State.sumWord V) := by
  constructor
  · intro j
    change Matrix.blockDiagonal' f * Matrix.blockDiagonal' (fun i => (U i).R.mat j) =
      Matrix.blockDiagonal' (fun i => (V i).R.mat j) * Matrix.blockDiagonal' f
    rw [← Matrix.blockDiagonal'_mul,← Matrix.blockDiagonal'_mul]
    exact congrArg Matrix.blockDiagonal' (funext fun i => (h i).1 j)
  · intro j
    change Matrix.blockDiagonal' f * Matrix.blockDiagonal' (fun i => (U i).A.mat j) =
      Matrix.blockDiagonal' (fun i => (V i).A.mat j) * Matrix.blockDiagonal' f
    rw [← Matrix.blockDiagonal'_mul,← Matrix.blockDiagonal'_mul]
    exact congrArg Matrix.blockDiagonal' (funext fun i => (h i).2 j)
end Maps

namespace Turn

def tensor (hb : Fits b t) (A : Turn U) (B : Turn V) :
    Turn (Letter.tensor b hb (read_valid b hb) U V) :=
  ⟨A.val ⊗ₖ B.val,A.inv ⊗ₖ B.inv,Maps.tensor b hb A.maps B.maps,
    Maps.tensor b hb A.maps_inv B.maps_inv,
    by rw [← Matrix.mul_kronecker_mul,A.right,B.right,Matrix.one_kronecker_one],
    by rw [← Matrix.mul_kronecker_mul,A.left,B.left,Matrix.one_kronecker_one]⟩

def dual (hb : Fits b t) (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
    (A : Turn U) : Turn (State.contra b hb hs U) :=
  ⟨A.invᵀ,A.valᵀ,Maps.transpose hb hs A.maps_inv,Maps.transpose hb hs A.maps,
    by rw [← Matrix.transpose_mul,A.right,Matrix.transpose_one],
    by rw [← Matrix.transpose_mul,A.left,Matrix.transpose_one]⟩

def block {m : ℕ} {U : Fin m → Letter.{0} t (read b)} (A : ∀ i, Turn (U i)) :
    Turn (State.sumWord U) :=
  ⟨Matrix.blockDiagonal' (fun i => (A i).val),Matrix.blockDiagonal' (fun i => (A i).inv),
    Maps.block (fun i => (A i).maps),Maps.block (fun i => (A i).maps_inv),
    by
      rw [← Matrix.blockDiagonal'_mul]
      exact (congrArg (Matrix.blockDiagonal' (m' := fun i => (U i).V))
        (show _ = (1 : ∀ i, Matrix (U i).V (U i).V K) from funext fun i => (A i).right)).trans
          Matrix.blockDiagonal'_one,
    by
      rw [← Matrix.blockDiagonal'_mul]
      exact (congrArg (Matrix.blockDiagonal' (m' := fun i => (U i).V))
        (show _ = (1 : ∀ i, Matrix (U i).V (U i).V K) from funext fun i => (A i).left)).trans
          Matrix.blockDiagonal'_one⟩

end Turn
end LeanK6.Power.Half.Double
