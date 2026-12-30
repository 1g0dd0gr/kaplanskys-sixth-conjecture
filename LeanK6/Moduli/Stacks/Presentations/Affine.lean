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

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Algebraic
open MvPolynomial

structure Affine where
  I : Type
  J : Type
  [vars : Fintype I]
  [rows : Fintype J]
  eqn : J → MvPolynomial I ℂ

attribute [instance] Affine.vars Affine.rows

def Affine.locus (X : Affine) (K : Type) [CommRing K] [Algebra ℂ K] : Set (X.I → K) :=
  {x | ∀ j, aeval x (X.eqn j) = 0}

abbrev Affine.Pt (X : Affine) (K : Type) [CommRing K] [Algebra ℂ K] :=
  ↥(X.locus K)

abbrev Affine.C (X : Affine) := X.Pt ℂ

structure Regular (X Y : Affine) where
  pol : Y.I → MvPolynomial X.I ℂ
  lands : ∀ (K : Type) [CommRing K] [Algebra ℂ K] (x : X.Pt K),
    (fun j => aeval x.val (pol j)) ∈ Y.locus K

namespace Regular

variable {X Y : Affine} (f : Regular X Y)

def app {K : Type} [CommRing K] [Algebra ℂ K] (x : X.Pt K) : Y.Pt K :=
  ⟨fun j => aeval x.val (f.pol j), f.lands K x⟩

abbrev map : X.C → Y.C := f.app

def ambient (z : X.I → ℂ) : Y.I → ℂ := fun j => aeval z (f.pol j)

theorem map_val (x : X.C) : (f.map x).val = f.ambient x.val := rfl

end Regular

end LeanK6.Divisibility.Algebraic
end
