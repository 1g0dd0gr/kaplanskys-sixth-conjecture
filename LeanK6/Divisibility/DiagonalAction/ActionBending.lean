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
public import LeanK6.Divisibility.DiagonalAction.ActionTesting

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.DiagonalAction
open CategoryTheory MonoidalCategory Module
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.TraceBounds LeanK6.TraceBounds.External LeanK6.TraceBounds.Plank
open LeanK6.Statements.Fusion LeanK6.IntegralTensors.RegularMeridian LeanK6.RegularTrace
open scoped Kronecker TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5500

variable {K H E : Type} [Field K] [Ring H] [HopfAlgebra K H] [Ring E] [HopfAlgebra K E]
local notation "𝓒" => RepCat K H
local notation "𝓔" => RepCat K E
open LeanK6.TraceBounds.Diagonal
open LeanK6.TraceBounds.Plank.SurfaceSummands
variable {n : ℕ} {d : Fin n → ℕ} (b : Basis (BlockIx d) K H) (hb : Fits b (matrixTable d))
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
  (be : Basis (BlockIx d × BlockIx d) K E) (hbe : Fits be (times (matrixTable d) (matrixTable d)))
  (he : read be = grid (read b) (cop (read b))) [hd : ∀ i, NeZero (d i)]

open ProductCenter
open scoped Matrix

local notation "X₀" => input b hb be hbe
local notation "L₀" => operator b hb hs be hbe he

variable (hse : Function.Involutive (HopfAlgebra.antipode K (A := E)))

theorem trace_inserted {U : 𝓒} (t : 𝟙_ 𝓔 ⟶ X₀ U) :
    Matrix.trace (RepCat.mat (inserted b hb hs be hbe he t)) =
      RepCat.mat (t ≫ partialTrace hse (L₀ U)) () () := by
  rw [RepCat.mat_comp,Matrix.mul_apply]
  change (∑ i : BlockIx d, RepCat.mat (inserted b hb hs be hbe he t) i i) =
    ∑ x : U.V × U.V, RepCat.mat (partialTrace hse (L₀ U)) () x * RepCat.mat t x ()
  simp_rw [inserted_entry]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [partialTrace_mat,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

variable {V : RepCat K H} (f g : V ⟶ V)

def bentTrace (V : 𝓒) : Matrix (V.V × V.V) (V.V × V.V) K :=
  Matrix.of fun x u =>
    RepCat.mat (partialTrace hse (L₀ (dualProduct V))) () ((u.1,x.1),(x.2,u.2))

omit hd in
theorem trace_against (R : X₀ (dualProduct V) ⟶ 𝟙_ 𝓔) :
    Matrix.trace ((RepCat.mat f ⊗ₖ RepCat.mat g) *
      Matrix.of (fun x u : V.V × V.V => RepCat.mat R () ((u.1,x.1),(x.2,u.2)))) =
      RepCat.mat (testVector b hb hs be hbe he f g ≫ R) () () := by
  rw [RepCat.mat_comp,Matrix.mul_apply]
  change _ = ∑ z : (V.V × V.V) × V.V × V.V, RepCat.mat R () z *
    RepCat.mat (testVector b hb hs be hbe he f g) z ()
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.kronecker_apply,Matrix.of_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [test_entry,mul_comm]

theorem bent_trace_identity :
    Matrix.trace ((RepCat.mat f ⊗ₖ RepCat.mat g) * bentTrace b hb hs be hbe he hse V) =
      (((∑ i, d i ^ 2 : ℕ) : K)) * Matrix.trace (RepCat.mat f * RepCat.mat g) := by
  rw [bentTrace,trace_against b hb hs be hbe he f g,← trace_inserted b hb hs be hbe he,inserted_test,
    RepCat.mat_smul,RepCat.mat_id,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,
    (diagonal_dimension b hb be hbe).2,mul_comm]

end LeanK6.Divisibility.DiagonalAction
end
