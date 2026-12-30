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

public import LeanK6.Divisibility.PartialTraces.ScalarLift
public import LeanK6.Divisibility.ProductActions.RDCoil
public import LeanK6.Divisibility.ProductActions.RDReal

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # One-variable matrix forms of the two diagonal covariance laws. -/
noncomputable section
namespace LeanK6.TraceBounds.Plank
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.TraceBounds.External LeanK6.TraceBounds.Diagonal
open LeanK6.LocalBridge LeanK6.TraceBounds.Center
open scoped TensorProduct Kronecker Matrix
set_option maxHeartbeats 410000
set_option maxRecDepth 4900
variable {K H ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {t : Table ι}
  [Ring H] [HopfAlgebra K H] (b : Basis ι K H) (hb : Fits b t)
  {V : Type} [Fintype V] [DecidableEq V] (U : Action t K V)



variable {X Y W : Type} [Fintype X] [Fintype Y] [Fintype W]
    [DecidableEq X] [DecidableEq Y] [DecidableEq W]

omit [DecidableEq X] [DecidableEq W] in
theorem op_block (L : X → Matrix W W K) (A : Matrix X X K) (B : Matrix W W K)
    (i j : W) (k : X) :
    (LeanK6.Flag.TensorSlots.State.op L * (A ⊗ₖ B)) i (k,j) =
    ((∑ l, A l k • L l) * B) i j := by
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,LeanK6.Flag.TensorSlots.State.op,
    Matrix.of_apply,Matrix.kronecker_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ac_rfl

omit [DecidableEq ι] [DecidableEq X] [DecidableEq Y] [DecidableEq W] in
theorem mix_core (O : X × Y → Matrix W W K) (l r : ι → Matrix W W K)
    (A : ι → Matrix X X K) (B : ι → Matrix Y Y K)
    (x : Slot ι → K) (h g : ι)
    (hl : ∀ i j, l h * O (i,j) = ∑ a, ∑ z, comul x h a z • ((∑ s, A a s i • O (s,j)) * l z))
    (hr : ∀ i j, r g * O (i,j) = ∑ c, ∑ d, comul x g c d • ((∑ s, B d s j • O (i,s)) * r c))
    (i : X) (j : Y) :
    l h * r g * O (i,j) =
      ∑ a : ι × ι, ∑ z : ι × ι, comul (grid x (cop x)) (h,g) a z •
        ((∑ u : X × Y, (A a.1 ⊗ₖ B a.2) u (i,j) • O u) * (l z.1 * r z.2)) := by
  rw [Matrix.mul_assoc,hr]
  simp only [Matrix.mul_sum,Matrix.mul_smul,← Matrix.mul_assoc (l h),hl,Matrix.sum_mul,
    Matrix.smul_mul,Finset.smul_sum,smul_smul,Matrix.kronecker_apply,Fintype.sum_prod_type,
    comul,grid,cop]
  -- The two summation orders are (c,d,y,a,z,x) and (a,d,z,c,x,y).
  conv_lhs =>
    enter [2,c,2,d]
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2,c,2,d,2,a]
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2,c,2,d,2,a,2,z]
    rw [Finset.sum_comm]
  -- The left summation order is now (c,d,a,z,x,y).
  conv_lhs =>
    enter [2,c]
    rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs =>
    enter [2,a]
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2,a,2,d]
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [Matrix.mul_assoc]
  congr 1
  ac_rfl


theorem sweep_left (h : ι) (i j : V) :
    before b h * orbit (read b) U (i,j) =
      ∑ a, ∑ c, comul (read b) h a c •
        ((∑ l, (dual b hb U).mat a l i • orbit (read b) U (l,j)) * before b c) := by
  have z := swellLeft b (realize b hb U) ((std K V).coord i) (std K V j) h
  have k := congrArg (LinearMap.toMatrix b.dualBasis b.dualBasis) z
  simp only [kernel_first b hb U,LinearMap.toMatrix_mul,map_sum,map_smul,← orbit_eq b hb U] at k
  exact k

include hb in
theorem sweep_right (h : ι) (i j : V) :
    after b h * orbit (read b) U (i,j) =
      ∑ a, ∑ c, comul (read b) h a c •
        ((∑ l, U.mat c l j • orbit (read b) U (i,l)) * after b a) := by
  have z := swellRight b (realize b hb U) ((std K V).coord i) (std K V j) h
  have k := congrArg (LinearMap.toMatrix b.dualBasis b.dualBasis) z
  simp only [kernel_second b hb U,LinearMap.toMatrix_mul,map_sum,map_smul,← orbit_eq b hb U] at k
  exact k


open LeanK6.PartialTrace
variable {y : Slot (ι × ι) → K} (he : y = grid (read b) (cop (read b)))
    (hv : Valid (times t t) y) (J : Action (times t t) K (V × V))
    (hJ : ∀ a c, J.mat (a,c) = (dual b hb U).mat a ⊗ₖ U.mat c)

include he hJ in
theorem feed :
    LeanK6.Flag.TensorSlots.State.good (J.tensor hv (surface b hb)) (surface b hb) (LeanK6.Flag.TensorSlots.State.op (orbit (read b) U)) := by
  rintro ⟨h,g⟩
  ext i ⟨⟨s,t'⟩,j⟩
  have k := congrArg (fun M => M i j)
    (mix_core (orbit (read b) U) (before b) (after b) (dual b hb U).mat U.mat (read b)
      h g (sweep_left b hb U h) (sweep_right b hb U g) s t')
  rw [← he] at k
  rw [surface_mat]
  simp only [Action.tensor,combine_apply,Matrix.mul_sum,Matrix.mul_smul,Matrix.sum_apply,
    Matrix.smul_apply,op_block, Fintype.sum_prod_type,surface_mat,hJ] at k ⊢
  exact k.symm

include he hJ in
theorem drain (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
    (E : Action (times t t) K Unit)
    (hE : ∀ a c, E.mat (a,c) () () = counit y (a,c)) :
    LeanK6.Flag.TensorSlots.State.good J E (Matrix.of fun (_ : Unit) i => ptr (orbit (read b) U) i) := by
  rintro ⟨a,c⟩
  ext ⟨⟩ ⟨i,j⟩
  rw [Matrix.mul_apply,Matrix.mul_apply, Fintype.sum_prod_type, hJ]
  conv_rhs => rw [Fintype.sum_unique]
  change _ = E.mat (a,c) () () * _
  rw [hE,he]
  change _ = (counit (read b) a * counit (read b) c) *
    Matrix.trace (orbit (read b) U (i,j))
  simp only [Matrix.of_apply,ptr,Matrix.kronecker_apply]
  calc
    _ = ∑ m, (dual b hb U).mat a m i *
        (∑ l, U.mat c l j * Matrix.trace (orbit (read b) U (m,l))) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      ac_rfl
    _ = counit (read b) c * ∑ m, (dual b hb U).mat a m i *
        Matrix.trace (orbit (read b) U (m,j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [trace_second b hb U hs]
      ac_rfl
    _ = _ := by rw [trace_first b hb U hs]; ac_rfl



end LeanK6.TraceBounds.Plank
