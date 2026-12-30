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

public import LeanK6.Moduli.UniversalCurve.Representability.SchemeTangent
public import LeanK6.Moduli.UniversalCurve.StableFamilies.SchemeParameter

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter

open CategoryTheory Opposite Bicategory Algebraic.Fibered RootComparison.Etale

variable {m r : ℕ} {S T U V : Site}

namespace Universal

open Data.Moving

variable {R : Type} [CommRing R] [Algebra ℂ R] {d : Data m R}
open Models.FamilyOf

def parameterOf (B : Seam d) : R :=
  (Models.FamilyOf.unique_parameter (S:=spec R) (large (S:=spec R) B) B).exists.choose

theorem parameter_specification (B : Seam d) :
    Parameter (S:=spec R) (large (S:=spec R) B) B (parameterOf B) :=
  (Models.FamilyOf.unique_parameter (S:=spec R) _ B).exists.choose_spec

theorem parameterOf_eq (B : Seam d) : parameterOf B = B.smoothing :=
  (unique_parameter (S:=spec R) B).unique
    ((Models.FamilyOf.parameter_iff (S:=spec R) _ B _).mp (parameter_specification B))
    (parameter_spec (S:=spec R) B)

theorem smoothing_coordinate (B : Seam d) : parameterOf B = B.t :=
  (parameterOf_eq B).trans B.smoothing_eq

end Universal

end LeanK6.Divisibility.RootAlgebra.Ratios
end
