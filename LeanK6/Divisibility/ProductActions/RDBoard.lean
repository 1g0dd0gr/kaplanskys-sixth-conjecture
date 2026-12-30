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

public import LeanK6.Divisibility.TensorProducts.Trace
public import LeanK6.Divisibility.TensorProducts.Table
public import LeanK6.Algebra.Antipode.Equivariance
public import LeanK6.TensorNorms.Filtrations.Dual
public import LeanK6.TensorNorms.Filtrations.Rebuild
public import LeanK6.Algebra.TracePairing

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # The double action on the diagonal object and its coefficient kernels. -/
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


/-- The diagonal object `B` in §7.2.  In matrix coordinates on the dual of the
split Hopf algebra, the two factors act by the commuting regular actions. -/
def surface : Action (times t t) K ι :=
  Block.rep (b.tensorProduct b) (times_fits b b hb hb)
    ((LinearMap.toMatrixAlgEquiv b.dualBasis).toAlgHom.comp
      (Algebra.TensorProduct.lift (leftAction K H) (rightAction K H) (reg_comm K H)))

abbrev before (a : ι) := LinearMap.toMatrix b.dualBasis b.dualBasis (leftAction K H (b a))
abbrev after (a : ι) := LinearMap.toMatrix b.dualBasis b.dualBasis (rightAction K H (b a))

theorem surface_mat (a c : ι) :
    (surface b hb).mat (a,c) = before b a * after b c := by
  change LinearMap.toMatrixAlgEquiv b.dualBasis
      (Algebra.TensorProduct.lift (leftAction K H) (rightAction K H) (reg_comm K H)
       ((b.tensorProduct b) (a,c))) = _
  rw [Basis.tensorProduct_apply,Algebra.TensorProduct.lift_tmul,map_mul]
  rfl

abbrev std (K V : Type) [Field K] [Fintype V] [DecidableEq V] := Pi.basisFun K V

def realize : H →ₐ[K] Module.End K (V → K) :=
  (LinearMap.toMatrixAlgEquiv (std K V)).symm.toAlgHom.comp (Block.actionHom b hb U)

omit [DecidableEq ι] in
theorem realize_mat (a : ι) :
    LinearMap.toMatrix (std K V) (std K V) (realize b hb U (b a)) = U.mat a := by
  exact ((LinearMap.toMatrixAlgEquiv (std K V)).apply_symm_apply _).trans
    (Block.basis_entry b hb U a)

omit [DecidableEq ι] in
theorem realize_dual (a : ι) :
    LinearMap.toMatrix (std K V) (std K V)
      (realize b hb U (HopfAlgebra.antipode K (b a))) =
    ((dual b hb U).mat a)ᵀ := by
  rw [dual_entry,Matrix.transpose_transpose,anti_exp b]
  simp only [map_sum,map_smul,realize_mat]

/-- Matrix of `L_U` on the basis input `eᶻ¹ ⊠ e_z₂` of `U* ⊠ U`.
The first coordinate selects a dual vector. -/
def orbit (x : Slot ι → K) (U : Action t K V) (z : V × V) : Matrix ι ι K :=
  coefficient x (fun a => U.mat a z.1 z.2)

theorem orbit_eq (i j : V) :
    orbit (read b) U (i,j) =
      LinearMap.toMatrix b.dualBasis b.dualBasis
        (kernel (realize b hb U) ((std K V).coord i) (std K V j)) := by
  ext a c
  have h : b.dualBasis c = b.coord c := by
    ext u
    rw [Basis.dualBasis_apply,Basis.coord_apply]
  rw [LinearMap.toMatrix_apply,Basis.dualBasis_repr,h,kernel_apply,diagonalMap_entry]
  have entry (a : ι) : (std K V).coord i (realize b hb U (b a) (std K V j)) = U.mat a i j := by
    simpa only [LinearMap.toMatrix_apply,Basis.coord_apply] using congrArg (fun M => M i j) (realize_mat b hb U a)
  simp only [entry]
  rfl

end LeanK6.TraceBounds.Plank
