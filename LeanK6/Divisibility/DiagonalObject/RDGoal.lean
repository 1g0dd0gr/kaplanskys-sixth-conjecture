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

public import LeanK6.Divisibility.DiagonalObject.Final
public import LeanK6.Divisibility.ProductActions.RDStage
public import LeanK6.Divisibility.ProductActions.RDBetaResolveNative
public import LeanK6.Divisibility.TensorProducts.BasisIndex
public import LeanK6.TensorNorms.Filtrations.Lifting
public import LeanK6.Divisibility.ProductActions.Crossing

public section

noncomputable section
namespace LeanK6.TraceBounds.Stage
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.TraceBounds.Center LeanK6.Ultra

/-- The central estimate is applied to the specialization of the same
split Hopf table over the algebraic closure of the rationals. -/
@[expose] def CostInput : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
    {H : Type} [Ring H] [HopfAlgebra (Local p) H]
    (b : Basis (BlockIx d) (Local p) H) (hb : Fits b (matrixTable d))
    (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A:=H))) (N : ℕ),
    N = Fintype.card (BlockIx d) →
    (∃ x : Slot (BlockIx d) → AlgebraicClosure ℚ,
      Valid (matrixTable d) x ∧ read b = scalarEmbedding p ∘ x) →
    ∃ Q : Central b hb N, Q.Ribbon hs

end LeanK6.TraceBounds.Stage
