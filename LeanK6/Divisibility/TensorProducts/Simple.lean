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

public import LeanK6.Divisibility.TensorProducts.Double
public import LeanK6.Algebra.Double.ActualBlocks
public import LeanK6.TensorNorms.WordNorms.Atlas

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Every simple object of the exterior double is a box, with coordinates. -/
noncomputable section
namespace LeanK6.TraceBounds.External
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open scoped TensorProduct Kronecker
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {K H ι HE : Type} [Field K] [Fintype ι] [DecidableEq ι] {t : Table ι}
  {n : ℕ} {d : Fin n → ℕ}

theorem block_eval {B : Type} [Ring B] [Algebra K B] (e : B ≃ₐ[K] SplitAlg K d)
    (i : Fin n) (z : B) :
    (Split.scalarUnit K d i).eval (Block.row (splitBasis e) z) = e z i := by
  ext r s
  simp only [Action.eval,LinearMap.coe_mk,AddHom.coe_mk,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,Split.scalar_unit_app,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,Block.row_app,Basis.coord_apply,splitBasis_repr]

variable [Ring H] [HopfAlgebra K H] (b : Basis ι K H) (hb : Fits b t)
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
  [Ring HE] [HopfAlgebra K HE] (be : Basis (ι × ι) K HE)
  (hbe : Fits be (times t t))
  (hee : read be = grid (read b) (cop (read b)))
  (e : Presented t (read b) ≃ₐ[K] SplitAlg K d)

def divided : Presented (times t t) (read be) ≃ₐ[K] SplitAlg K (tensorSizes d d) :=
  (presented b hb hs be hbe hee).trans (tensorOfSplit K d d e e)

variable {z : Slot (BlockIx d) → K} {ze : Slot (BlockIx (tensorSizes d d)) → K}
  (γ : Block.Realizes.{0} (Block.gens (splitBasis e) (split_fits e) (universal t (read b))) z)
  (Γ : Block.Realizes.{0} (Block.gens (splitBasis (divided b hb hs be hbe hee e)) (split_fits (divided b hb hs be hbe hee e)) (universal (times t t) (read be))) ze)

omit [DecidableEq ι] in
theorem component_R (i : Fin n) (g : ι) :
    (γ.simpF i).R.mat g = e ((universal t (read b)).R g) i := block_eval e i ((universal t (read b)).R g)

omit [DecidableEq ι] in
theorem component_A (i : Fin n) (g : ι) :
    (γ.simpF i).A.mat g = e ((universal t (read b)).A g) i := block_eval e i ((universal t (read b)).A g)

theorem components (a : Fin (n*n)) :
    ∃ u v : Fin n, ∃ q : (Γ.simpF a).V ≃ (γ.simpF u).V × (γ.simpF v).V,
    (∀ i, (Γ.simpF a).R.mat i =
      ((exterior b hb hs hee (γ.simpF u) (γ.simpF v)).R.mat i).submatrix q q) ∧
    (∀ i, (Γ.simpF a).A.mat i =
      ((exterior b hb hs hee (γ.simpF u) (γ.simpF v)).A.mat i).submatrix q q) := by
  obtain ⟨k,q,hq⟩ := tensorOfSplit_block K d d e e a
  refine ⟨k.1,k.2,q,?_,?_⟩
  · rintro ⟨i,j⟩
    refine (block_eval (divided b hb hs be hbe hee e) a ((universal (times t t) (read be)).R (i,j))).trans ?_
    change tensorOfSplit K d d e e ((placed b hb hs hee).lift (genR _ _ (i,j))) a =
      ((γ.simpF k.1).R.mat i ⊗ₖ (γ.simpF k.2).R.mat j).submatrix q q
    rw [Pair.liftR,placed_R,hq,component_R,component_R]
  · rintro ⟨i,j⟩
    refine (block_eval (divided b hb hs be hbe hee e) a ((universal (times t t) (read be)).A (i,j))).trans ?_
    change tensorOfSplit K d d e e ((placed b hb hs hee).lift (genA _ _ (i,j))) a =
      ((γ.simpF k.1).A.mat i ⊗ₖ flipA (read b) (γ.simpF k.2).A.mat j).submatrix q q
    rw [Pair.liftA,placed_A,hq,component_A]
    simp only [flipA,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,component_A]

end LeanK6.TraceBounds.External
