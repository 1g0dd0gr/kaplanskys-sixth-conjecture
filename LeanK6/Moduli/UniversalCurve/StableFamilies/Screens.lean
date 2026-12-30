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

public import LeanK6.Moduli.UniversalCurve.Components.Branch

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 70000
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

theorem line_ext (X : Site) {a b : line X ⟶ A}
    (e : ∀ {Y : Site} (f : Y ⟶ X) (w : PLine Y.unop),
      (ofPair f w).val ≫ a = (ofPair f w).val ≫ b) : a = b := by
  apply over_test
  intro Y u
  let f := AlongMap.target (proj X) u
  let v : Models.At (proj X) f := AlongMap.toPoint (proj X) u
  obtain ⟨P,c,h⟩ := represented f v
  apply Models.separated c
  intro Z g hg
  obtain ⟨w,t⟩ := h g hg
  have r : send g ≫ u = (ofPair (g ≫ f) w).val := congrArg Subtype.val t
  rw [← Category.assoc,← Category.assoc,r,e]

theorem screen_self : branch hm d V ≫ screen hm d V = 𝟙 _ := by
  apply line_ext
  intro Y f w
  rw [← Category.assoc,branch_point,screen_point,at_component,Category.comp_id]

def constant (z : PLine K) : space (spec K) ⟶ line (spec K) :=
  (ofPair (𝟙 (spec K)) z).val

theorem constant_base (z : PLine K) : constant z ≫ proj (spec K) = 𝟙 _ :=
  (ofPair (𝟙 (spec K)) z).property.trans ((algSpec (CommRingCat.of ℂ)).map_id _)

theorem send_constant (z : PLine K) (f : Y ⟶ spec K) :
    send f ≫ constant z = (ofPair f (PLine.map f.unop.hom.toRingHom z)).val := by
  have t := congrArg Subtype.val (ofPair_pull (𝟙 (spec K)) z f)
  change send f ≫ constant z =
    (ofPair (f ≫ 𝟙 (spec K)) (PLine.map f.unop.hom.toRingHom z)).val at t
  rw [Category.comp_id] at t
  exact t

theorem screen_outside (h : ¬ V.val ⊆ W.val) :
    branch hm d V ≫ screen hm d W = proj (spec K) ≫ constant (PLine.infinity (R:=K)) := by
  apply line_ext
  intro Y f z
  rw [← Category.assoc,branch_point,screen_point,seen_outside d _ h,
    ← Category.assoc,(ofPair f z).property,send_constant,PLine.map_infinity]

theorem screen_above (h : V.val ⊂ W.val) :
    branch hm d V ≫ screen hm d W =
      proj (spec K) ≫ constant (PLine.affine (axisValue d W (first V))) := by
  apply line_ext
  intro Y f z
  rw [← Category.assoc,branch_point,screen_point,seen_above d _ h,
    ← Category.assoc,(ofPair f z).property,send_constant,PLine.map_affine]

end Geometry

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
