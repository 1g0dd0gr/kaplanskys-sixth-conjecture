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

public import LeanK6.Divisibility.ProductActions.RDBoard

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # The two translated coordinate kernels. -/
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

local notation "e" => std K V
local notation "ρ" => realize b hb U

omit [DecidableEq ι] in
theorem translated (h : ι) (j : V) :
    ρ (b h) (e j) = ∑ l, U.mat h l j • e l := by
  let u := ρ (b h) (e j)
  refine ((std K V).sum_repr u).symm.trans ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← realize_mat b hb U h,LinearMap.toMatrix_apply]

omit [DecidableEq ι] in
theorem reflected (h : ι) (j : V) :
    dualAction K H ρ (b h) ((std K V).coord j) = ∑ l, (dual b hb U).mat h l j • (std K V).coord l := by
  let u := dualAction K H ρ (b h) ((std K V).coord j)
  refine ((std K V).dualBasis.sum_repr u).symm.trans ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  have h1 : (std K V).dualBasis l = (std K V).coord l := by
    apply LinearMap.ext
    intro v
    rw [Basis.dualBasis_apply,Basis.coord_apply]
  have h2 := congrArg (fun M => M j l) (realize_dual b hb U h)
  simp only [LinearMap.toMatrix_apply,Matrix.transpose_apply] at h2
  rw [Basis.dualBasis_repr,h1,← h2]
  rfl

omit [DecidableEq ι] in
theorem kernel_first (h : ι) (i j : V) :
    kernel ρ (dualAction K H ρ (b h) ((std K V).coord i)) (e j) =
      ∑ l, (dual b hb U).mat h l i • kernel ρ ((std K V).coord l) (e j) := by
  rw [reflected b hb U h i]
  apply LinearMap.ext
  intro ℓ
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,kernel_apply,pureTensor,
    TensorProduct.sum_tmul,← TensorProduct.smul_tmul',map_sum,map_smul]

omit [DecidableEq ι] in
theorem kernel_second (h : ι) (i j : V) :
    kernel ρ ((std K V).coord i) (ρ (b h) (e j)) =
      ∑ l, U.mat h l j • kernel ρ ((std K V).coord i) (e l) := by
  rw [translated b hb U h j]
  apply LinearMap.ext
  intro ℓ
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,kernel_apply,pureTensor,
    TensorProduct.tmul_sum,TensorProduct.tmul_smul,map_sum,map_smul]

theorem trace_first (hs : Function.Involutive (HopfAlgebra.antipode K (A:=H)))
    (h : ι) (i j : V) :
    ∑ l, (dual b hb U).mat h l i * Matrix.trace (orbit (read b) U (l,j)) =
      counit (read b) h * Matrix.trace (orbit (read b) U (i,j)) := by
  have z := trace_left ρ hs ((std K V).coord i) (e j) (b h)
  simp only [invariantTrace,kernel_first b hb U,map_sum,map_smul,smul_eq_mul,
    LinearMap.trace_eq_matrix_trace K b.dualBasis,← orbit_eq b hb U,Matrix.trace_sum,Matrix.trace_smul] at z
  exact z

include hb in
theorem trace_second (hs : Function.Involutive (HopfAlgebra.antipode K (A:=H)))
    (h : ι) (i j : V) :
    ∑ l, U.mat h l j * Matrix.trace (orbit (read b) U (i,l)) =
      counit (read b) h * Matrix.trace (orbit (read b) U (i,j)) := by
  have z := trace_right ρ hs ((std K V).coord i) (e j) (b h)
  simp only [invariantTrace,kernel_second b hb U,map_sum,map_smul,smul_eq_mul,
    LinearMap.trace_eq_matrix_trace K b.dualBasis,← orbit_eq b hb U,Matrix.trace_sum,Matrix.trace_smul] at z
  exact z

end LeanK6.TraceBounds.Plank
