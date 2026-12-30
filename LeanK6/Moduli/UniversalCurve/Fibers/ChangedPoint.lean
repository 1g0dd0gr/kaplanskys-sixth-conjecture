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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.AffineChange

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

namespace Comparison

variable {m : ℕ} {p : A ⟶ B} (R : Comparison m p) (hm : 2 ≤ m)

open Change

variable (t : space X ⟶ B) (d : Data m X.unop) (e : R.base t = global d)

theorem onChange_point (a : space X ⟶ Change.source p t)
    (h : a ≫ toBase p t = 𝟙 _) (w : Data.Curve d)
    (k : R.moving (a ≫ original p t) = (embed (S:=X) d w).val) :
    a ≫ R.onChange hm t d e = FamilyOf.raw hm d (𝟙 X) w := by
  apply pullback.hom_ext
  · change _ ≫ FamilyOf.π hm d = _ ≫ FamilyOf.π hm d
    rw [Category.assoc,onChange_base,h,FamilyOf.raw_base,send,CategoryTheory.Functor.map_id]
  · change _ ≫ FamilyOf.total hm d = _ ≫ FamilyOf.total hm d
    apply (sections hm X).injective
    rw [Category.assoc,onChange_total,← Category.assoc,moving_test,k]
    exact congrArg Subtype.val (FamilyOf.points_realize hm d (𝟙 X) w).symm

variable {K : Type} [Field K] [Algebra ℂ K]

open Geometry Components

theorem axis_value (v : space (spec K) ⟶ B) (q : Data m K)
    (r : R.base v = global (S:=spec K) q)
    (a : space (spec K) ⟶ Change.source p v)
    (h : a ≫ toBase p v = 𝟙 _) (w : Data.Curve q)
    (k : R.moving (a ≫ original p v) = (embed (S:=spec K) q w).val)
    (V : Vtx q) (z : PLine K) (s : Components.eval (anchors V).ne w = z) :
    (a ≫ R.onChange hm v q r) ≫ screen hm q V = constant z := by
  rw [onChange_point _ _ _ _ _ _ h w k,screen_point]
  exact congrArg (constant (K:=K)) s

end Comparison

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
