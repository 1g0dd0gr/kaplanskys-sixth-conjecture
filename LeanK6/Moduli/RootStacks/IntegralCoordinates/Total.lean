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

public import Mathlib.Algebra.Ring.Pi
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section
noncomputable section

namespace LeanK6.Divisibility.RootAlgebra.Normalization

variable {R ι : Type} [CommRing R] (I : ι → Ideal R)

abbrev Total := ∀ i, FractionRing (R ⧸ I i)

def toTotal : R →+* Total I :=
  RingHom.pi fun i =>
    (algebraMap (R ⧸ I i) (FractionRing (R ⧸ I i))).comp (Ideal.Quotient.mk (I i))

abbrev Base := (toTotal I).range

theorem toTotal_apply (r : R) (i : ι) :
    toTotal I r i = algebraMap (R ⧸ I i) _ (Ideal.Quotient.mk (I i) r) := rfl

end LeanK6.Divisibility.RootAlgebra.Normalization
end
