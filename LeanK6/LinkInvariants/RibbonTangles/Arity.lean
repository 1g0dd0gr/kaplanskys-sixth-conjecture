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

public import LeanK6.LinkInvariants.RibbonTangles.Pack

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Removing the terminal unit strands at a vertex (§5.2) -/

noncomputable section
namespace LeanK6.Ribbon
open LeanK6.GroundField LeanK6.ColoredSpheres.Braid LeanK6.IntegralTensors.RegularMeridian
open BraidClosure Module Matrix
open scoped Kronecker TensorProduct

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5200

variable {K J : Type} [Field K] [Ring J] [HopfAlgebra K J]
    {n : ℕ} {d : Fin n → ℕ} {ρ : J ≃ₐ[K] SplitAlg K d}
    {T : Crossing K J} {hs : Function.Involutive (HopfAlgebra.antipode K (A := J))}



open LeanK6.TraceBounds.AntipodeTrace LeanK6.IntegralTensors.Orbit

variable [CharZero K] [∀ i, NeZero (d i)]


namespace Pack

variable {I : Type*} {m : I → ℕ} {L : Integral K J}
    (A : ∀ i, Cable ρ T hs L (m i)) {s t : List I}
    {E : Type} {c : E → I} {u v w z : List E}


attribute [local implicit_reducible] bundle
open Signed

theorem one_in (i : I) (x : WordIndex m [i]) :
    (show Matrix (A i).X.V (bundle A [i]).V K from
      Rep.shift K (Equiv.prodPUnit (A i).X.V)) * col A [i] x =
      (A i).col (x 0) :=
  tall_right _

theorem one_out (i : I) (x : WordIndex m [i]) :
    row A [i] x * (show Matrix (bundle A [i]).V (A i).X.V K from
      Rep.shift K (Equiv.prodPUnit (A i).X.V).symm) =
      (A i).row (x 0) :=
  wide_right' _

def two_in (i j : I) :
    Matrix ((A i).X.V × (A j).X.V) (bundle A [i,j]).V K :=
  (1 : Matrix (A i).X.V (A i).X.V K) ⊗ₖ Rep.shift K (Equiv.prodPUnit (A j).X.V)

def two_out (i j : I) :
    Matrix (bundle A [i,j]).V ((A i).X.V × (A j).X.V) K :=
  (1 : Matrix (A i).X.V (A i).X.V K) ⊗ₖ Rep.shift K (Equiv.prodPUnit (A j).X.V).symm

theorem two_in_arrow (i j : I) :
    Arrow (bundle A [i,j]) ((A i).X.tensor (A j).X) (two_in A i j) :=
  (Arrow.ident (A i).X).pair (Arrow.right (A j).X)

theorem two_out_arrow (i j : I) :
    Arrow ((A i).X.tensor (A j).X) (bundle A [i,j]) (two_out A i j) :=
  (Arrow.ident (A i).X).pair (Arrow.rightInv (A j).X)

theorem two_in_col (i j : I) (x : WordIndex m [i,j]) :
    two_in A i j * col A [i,j] x = tall ((A i).col (x 0)) ((A j).col (x 1)) := by
  change ((1 : Matrix (A i).X.V (A i).X.V K) ⊗ₖ Rep.shift K (Equiv.prodPUnit (A j).X.V)) *
    tall ((A i).col (x 0)) (tall ((A j).col (x 1)) (1 : Matrix Unit Unit K)) = _
  rw [tall_mul,Matrix.one_mul,tall_right]

theorem two_out_row (i j : I) (x : WordIndex m [i,j]) :
    row A [i,j] x * two_out A i j = wide ((A i).row (x 0)) ((A j).row (x 1)) := by
  change wide ((A i).row (x 0)) (wide ((A j).row (x 1)) (1 : Matrix Unit Unit K)) *
    ((1 : Matrix (A i).X.V (A i).X.V K) ⊗ₖ Rep.shift K (Equiv.prodPUnit (A j).X.V).symm) = _
  rw [wide_mul,Matrix.mul_one,wide_right']

theorem point (i : I) {f : Matrix (A i).X.V Unit K} (h : Arrow unit (A i).X f) :
    drawn A [] [i] (fun y _ => ((A i).row (y 0) * f) () ()) := by
  refine ⟨_,h.trans (Arrow.rightInv (A i).X),?_⟩
  funext y x
  rw [values,col,Matrix.mul_one,← Matrix.mul_assoc,one_out]

theorem binary (i j k : I) {f : Matrix (A k).X.V ((A i).X.V × (A j).X.V) K}
    (h : Arrow ((A i).X.tensor (A j).X) (A k).X f) :
    drawn A [i,j] [k] (fun y x =>
      ((A k).row (y 0) * (f * tall ((A i).col (x 0)) ((A j).col (x 1)))) () ()) := by
  refine ⟨_,((two_in_arrow A i j).trans h).trans (Arrow.rightInv (A k).X),?_⟩
  funext y x
  rw [values,← Matrix.mul_assoc (row A [k] y),one_out,Matrix.mul_assoc _ (f * two_in A i j),
    Matrix.mul_assoc f,two_in_col]

theorem trace (i j : I) {f : Matrix Unit ((A i).X.V × (A j).X.V) K}
    (h : Arrow ((A i).X.tensor (A j).X) unit f) :
    drawn A [i,j] [] (fun _ x =>
      (f * tall ((A i).col (x 0)) ((A j).col (x 1))) () ()) := by
  refine ⟨_,(two_in_arrow A i j).trans h,?_⟩
  funext y x
  rw [values,row,Matrix.one_mul,Matrix.mul_assoc,two_in_col]

theorem cotrace (i j : I) {f : Matrix ((A i).X.V × (A j).X.V) Unit K}
    (h : Arrow unit ((A i).X.tensor (A j).X) f) :
    drawn A [] [i,j] (fun y _ =>
      (wide ((A i).row (y 0)) ((A j).row (y 1)) * f) () ()) := by
  refine ⟨_,h.trans (two_out_arrow A i j),?_⟩
  funext y x
  rw [values,col,Matrix.mul_one,← Matrix.mul_assoc,two_out_row]

end Pack
end LeanK6.Ribbon
