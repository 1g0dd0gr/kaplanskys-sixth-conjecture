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

public import LeanK6.LinkInvariants.RibbonTangles.BraidClosure.Cogram
public import LeanK6.LinkInvariants.RibbonTangles.Pack

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # The cable of a pair of words with its chosen dual bases (§5.2) -/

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


namespace Cable

variable {r k : ℕ} (L : Integral K J) (U V : Signed ρ T hs)
    (β : Basis (Fin r) K (Rep.Maps U.P V.P))

def test (i : Fin r) : Matrix Unit (U.V × V.V) K :=
  Matrix.of fun _ z => Rep.rows U.P V.P L hs β i z

theorem test_fixed (i : Fin r) :
    Rep.Hom (Rep.cable U.P V.P) (Rep.unit K J) (test L U V β i) := by
  intro a
  let D := Rep.rows U.P V.P L hs β
  let C := Rep.columns U.P V.P β
  let P := Rep.cable U.P V.P
  have h : D * P L.e = D := by
    have e : C * D = P L.e := Rep.columns_rows _ _ _ _ _
    rw [← e,← Matrix.mul_assoc,show D * C = 1 from Rep.rows_columns _ _ _ _ _,Matrix.one_mul]
  have he : D * P a = Coalgebra.counit (R := K) a • D := by
    calc
      _ = D * P L.e * P a := by rw [h]
      _ = _ := by rw [Matrix.mul_assoc,← map_mul,L.right,map_smul,Matrix.mul_smul,h]
  rw [Rep.unit_apply,Matrix.smul_mul,Matrix.one_mul]
  ext u z
  exact (congrArg (fun M => M i z) he).symm

theorem test_vector (i : Fin r) (f : Rep.Maps U.P V.P) :
    (test L U V β i * Rep.column f.val) () () = β.repr f i :=
  Rep.rows_vector U.P V.P L hs β f i

theorem test_projector :
    ∑ i, Rep.column (β i).val * test L U V β i = Rep.cable U.P V.P L.e := by
  rw [← Rep.columns_rows U.P V.P L hs β]
  ext x y
  simp only [Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_unique,test,Matrix.of_apply,
    Rep.columns_apply,Rep.column_apply]

/-- The rows retract on the whole unit-isotypic summand. They are fixed
by duality against the given columns, also for a zero-dimensional Hom. -/
def wire : Cable ρ T hs L r where
  X := U.wire V
  col i := Rep.column (β i).val
  row := test L U V β
  vertex i := (Rep.bend_iff U.P V.P hs _).mpr (β i).property
  covector := test_fixed L U V β
  delta i j := by
    rw [test_vector L U V β i (β j),Basis.repr_self_apply]
    simp [eq_comm]
  project := test_projector L U V β

variable (γ : Basis (Fin k) K (Rep.Maps V.P U.P))

theorem pairing (i : Fin r) (j : Fin k) :
    (Rep.traceOut K U.V V.V *
      tall (X := U.V × V.V) (Y := V.V × U.V) ((wire L U V β).col i) ((wire L V U γ).col j)) () () =
        Matrix.trace ((γ j).val * (β i).val) := by
  rw [tall_eq,← Matrix.mul_assoc,Rep.mul_shift,Rep.traceOut_eval,Matrix.trace_mul_comm]
  change ((Rep.columns U.P V.P β)ᵀ * Rep.shift K (Equiv.prodComm V.V U.V) *
    Rep.columns V.P U.P γ) i j = _
  rw [← Rep.gram_eq]
  rfl

theorem copairing (i : Fin r) (j : Fin k) :
    (wide (X := U.V × V.V) (Y := V.V × U.V) ((wire L U V β).row i) ((wire L V U γ).row j) *
      Rep.traceIn K V.V U.V) () () =
        Rep.cogram V.P U.P L hs γ β i j := by
  rw [wide_eq,Matrix.mul_assoc,Rep.shift_mul,Rep.traceIn_eval]
  rfl

end Cable
end LeanK6.Ribbon
