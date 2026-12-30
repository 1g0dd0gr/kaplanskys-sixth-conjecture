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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.PointMaps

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


open CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models

variable {X Y Z W : Site} {F : Siteᵒᵖ ⥤ Type 1}


open Universal AlgebraicGeometry

variable {A B D : SchemeOver}

namespace FamilyOf

variable {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (d : Data m X.unop) (e : Data n X.unop)

open ProjectiveLine

variable {i j : Fin m} (h : i ≠ j)

def direction : Relative (S:=X) d (standard X.unop) where
  eval _ p := (coordinate _).symm (Components.eval h p)
  natural f g p :=
    (coord_pull f g (Components.eval h p)).trans
      (congrArg (coordinate (imageOf (standard X.unop) (g ≫ f))).symm
        (Components.eval_map g.unop.hom.toRingHom p h).symm)

def projectTo : curve hm d ⟶ line X :=
  morphism hm le_rfl d (standard X.unop) (direction d h)

theorem project_at (f : Y ⟶ X) (p : Data.Curve (imageOf d f)) :
    raw hm d f p ≫ projectTo hm d h = (ofPair f (Components.eval h p)).val :=
  to_line hm d (direction d h) f p (Components.eval h p) rfl

theorem project_base : projectTo hm d h ≫ proj X = π hm d :=
  over hm le_rfl d (standard X.unop) (direction d h)

end FamilyOf

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
