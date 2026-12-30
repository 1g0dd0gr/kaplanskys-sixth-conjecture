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

public import LeanK6.Divisibility.TensorProducts.CoverSum

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.TraceBounds.External
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.TraceBounds.Center
open scoped Kronecker Matrix
set_option maxHeartbeats 650000
set_option maxRecDepth 4500

section
variable {K : Type} [Field K] {U V W Z I J : Type} [Fintype I] [Fintype J]

theorem sum_kron_matrix (A : I → Matrix U V K) (B : J → Matrix W Z K)
    (a : I → K) (b : J → K) :
    (∑ i, a i • A i) ⊗ₖ (∑ j, b j • B j) =
    ∑ ij : I × J, (a ij.1 * b ij.2) • (A ij.1 ⊗ₖ B ij.2) := by
  ext ⟨u,w⟩ ⟨v,z⟩
  simp only [Matrix.kronecker_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [sum_prod]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end

variable {K H ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {t : Table ι}
  [Ring H] [HopfAlgebra K H] {b : Basis ι K H} {hb : Fits b t}
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
  {HE : Type} [Ring HE] [HopfAlgebra K HE]
  {be : Basis (ι × ι) K HE} (hbe : Fits be (times t t))
  (hse : Function.Involutive (HopfAlgebra.antipode K (A := HE)))
  {he : read be = grid (read b) (cop (read b))}

local notation "dualW" => LeanK6.Flag.TensorSlots.State.contra

def Tile.dual (X : Tile b hb) : Tile b hb :=
  ⟨_,_,X.l.dual hs,X.r.dual hs⟩

theorem box_R (X : Tile b hb) (i : ι × ι) :
    (X.out hs he).R.mat i = X.L.R.mat i.1 ⊗ₖ X.R.R.mat i.2 := rfl

theorem box_A (X : Tile b hb) (i : ι × ι) :
    (X.out hs he).A.mat i = X.L.A.mat i.1 ⊗ₖ flipA (read b) X.R.A.mat i.2 := rfl

include he in
omit [Fintype ι] [DecidableEq ι] in
theorem anti_grid (i j : ι × ι) :
    antipode (read be) i j = antipode (read b) i.1 j.1 * antipode (read b) i.2 j.2 := by rw [he]; rfl

include hs in
theorem flip_transpose {A : Type} [Fintype A] [DecidableEq A] (m : ι → Matrix A A K) :
    flipA (read b) (fun j => (flipA (read b) m j)ᵀ) = fun j => (m j)ᵀ := by
  funext i
  change (∑ j, antipode (read b) j i • (flipA (read b) m j)ᵀ) = (m i)ᵀ
  simp_rw [← Matrix.transpose_smul]
  rw [← Matrix.transpose_sum]
  change (flipA (read b) (flipA (read b) m) i)ᵀ = _
  rw [flip_twice (involutive_read b hs)]

theorem dual_box_R (X : Tile b hb) (i : ι × ι) :
    ((X.dual hs).out hs he).R.mat i = (dualW be hbe hse (X.out hs he)).R.mat i := by
  rw [box_R]
  change (dual b hb X.L.R).mat i.1 ⊗ₖ (dual b hb X.R.R).mat i.2 =
    (dual be hbe (X.out hs he).R).mat i
  simp only [dual_entry,box_R,anti_grid (he:=he)]
  have ht (A : Matrix X.L.V X.L.V K) (B : Matrix X.R.V X.R.V K) :
      Aᵀ ⊗ₖ Bᵀ = (A ⊗ₖ B)ᵀ := rfl
  rw [ht,sum_kron_matrix]

theorem dual_box_A (X : Tile b hb) (i : ι × ι) :
    ((X.dual hs).out hs he).A.mat i = (dualW be hbe hse (X.out hs he)).A.mat i := by
  rw [box_A]
  change (dualCo b X.L.A).mat i.1 ⊗ₖ
      flipA (read b) (dualCo b X.R.A).mat i.2 = (dualCo be (X.out hs he).A).mat i
  have ht (A : Matrix X.L.V X.L.V K) (B : Matrix X.R.V X.R.V K) :
      Aᵀ ⊗ₖ Bᵀ = (A ⊗ₖ B)ᵀ := rfl
  change (flipA (read b) X.L.A.mat i.1)ᵀ ⊗ₖ
      flipA (read b) (fun j => (flipA (read b) X.R.A.mat j)ᵀ) i.2 = _
  rw [congrFun (flip_transpose (b := b) hs X.R.A.mat) i.2,ht]
  change _ = (∑ j : ι × ι, antipode (read be) j i • (X.out hs he).A.mat j)ᵀ
  congr 1
  conv_rhs => simp only [anti_grid (he:=he),box_A]
  change (flipA (read b) X.L.A.mat i.1) ⊗ₖ X.R.A.mat i.2 = _
  rw [← sum_kron_matrix X.L.A.mat (flipA (read b) X.R.A.mat)
    (fun j => antipode (read b) j i.1) (fun j => antipode (read b) j i.2)]
  change (flipA (read b) X.L.A.mat i.1) ⊗ₖ X.R.A.mat i.2 =
    (flipA (read b) X.L.A.mat i.1) ⊗ₖ flipA (read b) (flipA (read b) X.R.A.mat) i.2
  rw [flip_twice (involutive_read b hs)]

omit [DecidableEq ι] in
theorem contra_tran {U V : Letter.{0} (times t t) (read be)}
    {a : Matrix V.V U.V K} (ha : a ∈ Maps U V) :
    aᵀ ∈ Maps (dualW be hbe hse V) (dualW be hbe hse U) := by
  constructor <;> intro i
  · change aᵀ * (dual be hbe V.R).mat i = (dual be hbe U.R).mat i * aᵀ
    simp only [dual_entry,← Matrix.transpose_mul]
    congr 1
    simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
    exact Finset.sum_congr rfl fun j _ => congrArg (_ • ·) (ha.1 j).symm
  · change aᵀ * (dualCo be V.A).mat i = (dualCo be U.A).mat i * aᵀ
    simp only [dualCo,← Matrix.transpose_mul]
    congr 1
    simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
    exact Finset.sum_congr rfl fun j _ => congrArg (_ • ·) (ha.2 j).symm

end LeanK6.TraceBounds.External
