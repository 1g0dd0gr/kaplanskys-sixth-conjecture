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

public import LeanK6.Divisibility.DiagonalObject.PrimeFinish
public import LeanK6.Algebra.Antipode.Involutivity
public import LeanK6.TensorNorms.ValuedFields.LocalExtension
public import LeanK6.TensorNorms.Filtrations.Rebuild
public import LeanK6.Algebra.Double.Split
public import LeanK6.Algebra.Splittings.Dominance
public import LeanK6.Divisibility.TensorProducts.Cop
public import LeanK6.Divisibility.TensorProducts.SplitTensor

public section

/-! # Reduction to a word of positive multiplicity in the valued field -/

noncomputable section
namespace LeanK6.TraceBounds.Center
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.Ultra LeanK6.LocalBridge

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {d : Fin n → ℕ}
    {H : Type} [Ring H] [HopfAlgebra (Local p) H]
    (b : Basis (BlockIx d) (Local p) H) (hb : Fits b (matrixTable d))

/-- A central object whose underlying representation contains every
simple summand. The same object will supply both exterior legs. -/
structure WordFrame (b : Basis (BlockIx d) (Local p) H) (_hb : Fits b (matrixTable d)) where
  invol : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))
  m : Fin n → ℕ
  covers : ∀ j, 0 < m j
  R : Action (matrixTable d) (Local p) (Coord d m)
  A : Coaction (read b) (Coord d m)
  mat : R.mat = rho (Local p) m
  yd : CompatibleActionCoaction R A

/-- Restrict a faithful representation of the split double. Since each
first diagonal idempotent survives the restriction, every multiplicity
is positive. -/
theorem frame [∀ i, NeZero (d i)]
    (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))) :
    Nonempty (WordFrame b hb) := by
  obtain ⟨l,a,_,e,_,hz⟩ := Block.split.{0} b hb hs
  let G := Block.gens (splitBasis e) (split_fits e) (universal (matrixTable d) (read b))
  obtain ⟨m,hm,U,hU⟩ := cover G (fun j => hz.detects ⟨j,0,0⟩)
  exact ⟨⟨hs,m,hm,G.action U,G.coaction U,hU,G.compatible U⟩⟩

end LeanK6.TraceBounds.Center
