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

public import LeanK6.Main

@[expose] public section

/-! # Kaplansky's sixth conjecture

We prove Kaplansky's sixth conjecture, which states that
for a finite-dimensional semisimple Hopf algebra H
over an algebraically closed field of characteristic zero
and every simple H-module V, 
the dimension of V divides the dimension of H.
-/


theorem kaplanskys_sixth_conjecture {K H V : Type*}
    [Field K] [CharZero K] [IsAlgClosed K]
    [Ring H] [HopfAlgebra K H] [FiniteDimensional K H] [IsSemisimpleRing H]
    [AddCommGroup V] [Module H V] [Module K V] [IsScalarTower K H V] [IsSimpleModule H V] :
    Module.finrank K V ∣ Module.finrank K H :=
  SphereIntegrality.divisibility