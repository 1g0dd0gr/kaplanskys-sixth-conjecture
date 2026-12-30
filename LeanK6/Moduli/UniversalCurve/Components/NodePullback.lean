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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.Screens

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

variable (N : Edge d)

def node : space (spec K) ⟶ Geometry.curve hm d :=
  constant (PLine.infinity (R:=K)) ≫ branch hm d N.val

theorem node_raw :
    node hm d N = FamilyOf.raw (X:=spec K) hm d (𝟙 (spec K))
      (junction d (RingHom.id K) N) := by
  unfold node constant
  exact branch_point hm d N.val (𝟙 (spec K)) PLine.infinity

theorem node_agreement :
    constant (PLine.infinity (R:=K)) ≫ branch hm d N.val =
      constant (PLine.affine (attaching d N)) ≫ branch hm d (upper d N) := by
  unfold constant
  rw [branch_point,branch_point]
  exact congrArg (FamilyOf.raw (X:=spec K) hm d (𝟙 (spec K)))
    (Components.glue d (RingHom.id K) N)

theorem node_pullback :
    IsPullback (constant (PLine.infinity (R:=K))) (constant (PLine.affine (attaching d N)))
      (branch hm d N.val) (branch hm d (upper d N)) :=
  split_pullback _ _ (screen hm d N.val) (screen hm d (upper d N))
    (π hm d) (proj (spec K)) _ _ (node_agreement hm d N)
    (branch_base hm d _) (branch_base hm d _) (constant_base _)
    (screen_self hm d _) (screen_self hm d _)
    (screen_above hm d _ _ (ascend d N)) (screen_outside hm d _ _ (ascend d N).2)

theorem intersection_scheme :
    IsPullback (constant (PLine.infinity (R:=K))).left
      (constant (PLine.affine (attaching d N))).left
      (branch hm d N.val).left (branch hm d (upper d N)).left :=
  (node_pullback hm d N).map (Over.forget _)

end Geometry

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
