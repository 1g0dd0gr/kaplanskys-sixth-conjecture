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

public import LeanK6.Moduli.UniversalCurve.Components.PointedDiscrete
public import LeanK6.Moduli.UniversalCurve.Components.PointedChange

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open scoped Classical

open Algebraic
open Moduli Moduli.Tree CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models
open Universal AlgebraicGeometry

namespace Pointed
variable {m : ℕ} {B B' B'' : SchemeOver}

variable {X : Pointed m B} {Y : Pointed m B'} {Z : Pointed m B''}
  {f : B ⟶ B'} {g : B' ⟶ B''} (hm : 2 ≤ m)

def equivalence (m : ℕ) (hm : 2 ≤ m) (B : SchemeOver) :
    Pointed m B ≌ Discrete (B ⟶ M m) :=
  DiscreteModel.equivalence (fun U : Pointed m B => U.base hm) (family hm)
    (base_eq hm) (lift hm) (thin hm) (family_base hm)

theorem inverse_base (x : Discrete (B ⟶ M m)) :
    ((equivalence m hm B).inverse.obj x).base hm = x.as :=
  Discrete.eq_of_hom ((equivalence m hm B).counitIso.hom.app x)

def reconstructed (X : Pointed m B) :
    X ≅ family hm (X.base hm) :=
  (equivalence m hm B).unitIso.app X

end Pointed

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
