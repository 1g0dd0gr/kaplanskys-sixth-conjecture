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

public import LeanK6.Moduli.Stacks.EtaleCharts.Criteria

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanK6.Divisibility.Algebraic
open Set Filter Topology
open scoped ContDiff
open MvPolynomial

def Affine.tangentSpace (X : Affine) (x : X.C) : Submodule ℂ (X.I → ℂ) where
  carrier := X.tangent x
  zero_mem' j := by rw [← PolynomialData.derivative,map_zero]
  add_mem' {u v} h k j := by
    rw [← PolynomialData.derivative,map_add,PolynomialData.derivative,PolynomialData.derivative,
      h j,k j,add_zero]
  smul_mem' a v h j := by
    rw [← PolynomialData.derivative,map_smul,PolynomialData.derivative,h j,smul_zero]

def TangentDim (X : Affine) (x : X.C) (n : ℕ) : Prop :=
  Module.finrank ℂ (X.tangentSpace x) = n

structure IndependentRows (X : Affine) (x : X.C) (n : ℕ) where
  K : Type
  [finite : Fintype K]
  row : K → X.J
  index : Fin n → X.I
  invertible : Function.Bijective (fun v : X.I → ℂ =>
    (v ∘ index, fun k : K => PolynomialData.jac (X.eqn (row k)) x.val v))
  coeff : X.J → K → ℂ
  span : ∀ j i, aeval x.val (pderiv i (X.eqn j)) =
    ∑ k, coeff j k * aeval x.val (pderiv i (X.eqn (row k)))

attribute [instance] IndependentRows.finite

end LeanK6.Divisibility.Algebraic
end
