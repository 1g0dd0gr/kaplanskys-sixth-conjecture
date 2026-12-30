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
public import LeanK6.Divisibility.DiagonalAction.ActionInsertion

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
local notation "B₀" => diagonal b hb be hbe

open ProductCenter
open scoped Matrix

local notation "X₀" => input b hb be hbe

variable {V : RepCat K H} (f g : V ⟶ V)

def dualProduct (V : 𝓒) : 𝓒 := dualRep V ⊗ V

def traceFunctional : dualProduct V ⟶ 𝟙_ 𝓒 :=
  dualRep V ◁ f ≫ leftEval V

def rightCoev (V : 𝓒) : 𝟙_ 𝓒 ⟶ dualProduct V :=
  RepCat.ofMat (Rep.up K V.V) (Rep.cup V.ρ hs)

def traceVector : 𝟙_ 𝓒 ⟶ dualProduct V :=
  rightCoev hs V ≫ dualRep V ◁ g

def unitDual : 𝟙_ 𝓒 ⟶ dualRep (𝟙_ 𝓒) :=
  RepCat.ofMat (1 : Matrix Unit Unit K) (by
    change Rep.Hom (Rep.unit K H) (Rep.dual (Rep.unit K H)) _
    rw [Rep.dunit]
    exact Rep.identity _)

def traceDual : 𝟙_ 𝓒 ⟶ dualRep (dualProduct V) :=
  unitDual ≫ dualHom (traceFunctional f)

def testVector : 𝟙_ 𝓔 ⟶ X₀ (dualProduct V) :=
  fromUnit b hb hs be hbe he (dualProduct V) (traceDual f) (traceVector hs g)

omit hd in
theorem functional_entry (x y : V.V) :
    RepCat.mat (traceFunctional f) () (x,y) = RepCat.mat f x y := by
  change (Rep.down K V.V * ((1 : Matrix V.V V.V K) ⊗ₖ RepCat.mat f)) () (x,y) = _
  simp [Matrix.mul_apply,Fintype.sum_prod_type,Rep.down,Matrix.one_apply]

omit hd in
theorem dual_entry (x y : V.V) :
    RepCat.mat (traceDual f) (x,y) () = RepCat.mat f x y := by
  change ((RepCat.mat (traceFunctional f))ᵀ * (1 : Matrix Unit Unit K)) (x,y) () = _
  rw [Matrix.mul_one,Matrix.transpose_apply,functional_entry]

omit hd in
theorem vector_entry (x y : V.V) :
    RepCat.mat (traceVector hs g) (x,y) () = RepCat.mat g y x := by
  change (((1 : Matrix V.V V.V K) ⊗ₖ RepCat.mat g) * Rep.up K V.V) (x,y) () = _
  simp [Matrix.mul_apply,Fintype.sum_prod_type,Rep.up,Rep.down,Matrix.one_apply]

omit hd in
theorem test_entry (x y z w : V.V) :
    RepCat.mat (testVector b hb hs be hbe he f g) ((x,y),(z,w)) () =
      RepCat.mat f x y * RepCat.mat g w z := by
  rw [testVector,fromUnit_entry]
  exact congrArg₂ (· * ·) (dual_entry f x y) (vector_entry hs g z w)

theorem inserted_test :
    inserted b hb hs be hbe he (testVector b hb hs be hbe he f g) =
      Matrix.trace (RepCat.mat f * RepCat.mat g) • 𝟙 (B₀) := by
  rw [inserted_scalar]
  congr 1
  change (∑ z : V.V × V.V, RepCat.mat (testVector b hb hs be hbe he f g) (z,z) ()) =
    ∑ x, (RepCat.mat f * RepCat.mat g) x x
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun y _ => test_entry b hb hs be hbe he f g x y x y

end LeanK6.Divisibility.DiagonalAction
end
