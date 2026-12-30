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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchFunctor

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical

variable {S T U V : Site}

open Algebraic RootAlgebra

namespace Clutching
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

open Framed SiteCover

theorem Normal.map_iso {a b : Framed m r S} (x : Normal a) (y : Normal b) (p : a ⟶ b) :
    frameHom x.obj y.obj (x.map y p) ≫ y.iso = x.iso ≫ p := by
  have e : frameHom x.obj y.obj (x.map y p) = inv (𝟙 _) ≫ res (𝟙 S) x.iso ≫ p ≫ inv y.iso :=
    x.transition_frame y (𝟙 S) p
  rw [e,IsIso.inv_id,Category.id_comp,res_refl]
  exact (Category.assoc _ _ _).trans (by rw [Category.assoc,IsIso.inv_hom_id,Category.comp_id])

namespace Rule
variable {A B : Atlas} [A.Prestack] [B.Prestack] (F : Rule A B m r)

def comparison (X : Section A complexPoint) (Y : Section B complexPoint) :
    frame ((roots m r).evaluate.obj (F.output X Y)) ⟶ F.obj (A.evaluate.obj X) (B.evaluate.obj Y) :=
  (F.selected X Y (𝟙 complexPoint) ((roots m r).supported (F.output X Y))).iso

theorem comparison_natural {X X' : Section A complexPoint} {Y Y' : Section B complexPoint}
    (p : X ⟶ X') (q : Y ⟶ Y') :
    frameHom _ _ ((roots m r).evaluate.map (F.outputHom p q)) ≫ F.comparison X' Y' =
      F.comparison X Y ≫ F.map (A.evaluate.map p) (B.evaluate.map q) :=
  Normal.map_iso (F.selected X Y (𝟙 complexPoint) ((roots m r).supported (F.output X Y)))
    (F.selected X' Y' (𝟙 complexPoint) ((roots m r).supported (F.output X' Y')))
    (F.map (A.evaluate.map p) (B.evaluate.map q))

end Rule

end Clutching

end LeanK6.Divisibility.RootComparison.Etale
end
