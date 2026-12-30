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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.AttachedLines

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 110000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models

variable {X Y Z W : Site} {F : Siteᵒᵖ ⥤ Type 1}


open Universal AlgebraicGeometry

variable {A B D : SchemeOver}

namespace Geometry

open Components ProjectiveLine

variable {m : ℕ} {K : Type} [Field K] [Algebra ℂ K]
variable (hm : 2 ≤ m) (d : Data m K) (V W : Vtx d)

variable {P : Scheme.{0}} {a : P ⟶ (space (spec K)).left}
variable [IsAlgClosed K] [PreconnectedSpace P] [AlgebraicGeometry.IsReduced P] [IsProper a]

theorem recognize (D : Lines d a)
    (f : P ⟶ (Geometry.curve hm d).left)
    (e : f ≫ (π hm d).left = a)
    (own : ∀ (V : Vtx d) (z : PLine K),
      (screen hm d V).left (f (D.map V (pt z))) = pt z) : IsIso f := by
  have := FamilyOf.proper (X:=spec K) hm d
  have : IsProper (f ≫ (π hm d).left) := e.symm ▸ ‹IsProper a›
  have : IsProper f := IsProper.of_comp f (π hm d).left
  have h (V : Vtx d) : D.map V ≫ f = (branch hm d V).left :=
    determined_by_axis hm d V _ (by rw [Category.assoc,e,D.base]) (own V)
  exact (D.lifts h).isIso

end Geometry

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
