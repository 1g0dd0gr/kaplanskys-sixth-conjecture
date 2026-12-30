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

public import LeanK6.Moduli.UniversalCurve.Components.BranchLift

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

namespace Lifts

variable {P : Scheme.{0}} {hm : 2 ≤ m} {d : Data m K}
variable {f : P ⟶ (Geometry.curve hm d).left} (L : Lifts hm d f)

def around (V : Vtx d) : (Geometry.curve hm d).left ⟶ P :=
  (screen hm d V).left ≫ L.map V

def center (N : Edge d) : (Geometry.curve hm d).left ⟶ P :=
  (π hm d).left ≫ (constant (PLine.infinity (R:=K))).left ≫ L.map N.val

theorem left_rule (V : Vtx d) : L.map V ≫ f ≫ L.around V = L.map V := by
  have k : (branch hm d V).left ≫ (screen hm d V).left = 𝟙 _ :=
    congrArg (fun a : line (spec K) ⟶ line (spec K) => a.left) (screen_self hm d V)
  rw [← Category.assoc,L.commute,around,← Category.assoc,k,Category.id_comp]

theorem to_parent (N : Edge d) :
    L.map N.val ≫ f ≫ L.around (upper d N) = L.map N.val ≫ f ≫ L.center N := by
  have k : (branch hm d N.val).left ≫ (screen hm d (upper d N)).left =
      (proj (spec K)).left ≫ (constant (PLine.affine (attaching d N))).left :=
    congrArg (fun a : line (spec K) ⟶ line (spec K) => a.left)
      (screen_above hm d N.val (upper d N) (ascend d N))
  have l : (branch hm d N.val).left ≫ (π hm d).left = (proj (spec K)).left :=
    congrArg (fun a : line (spec K) ⟶ space (spec K) => a.left) (branch_base hm d N.val)
  rw [← Category.assoc,← Category.assoc (L.map N.val) f,L.commute,around,center,
    ← Category.assoc, k, ← Category.assoc (branch hm d N.val).left (π hm d).left,
    l,Category.assoc,L.meet]

theorem to_child (N : Edge d) :
    L.map (upper d N) ≫ f ≫ L.around N.val = L.map (upper d N) ≫ f ≫ L.center N := by
  have k : (branch hm d (upper d N)).left ≫ (screen hm d N.val).left =
      (proj (spec K)).left ≫ (constant (PLine.infinity (R:=K))).left :=
    congrArg (fun a : line (spec K) ⟶ line (spec K) => a.left)
      (screen_outside hm d (upper d N) N.val (ascend d N).2)
  have l : (branch hm d (upper d N)).left ≫ (π hm d).left = (proj (spec K)).left :=
    congrArg (fun a : line (spec K) ⟶ space (spec K) => a.left) (branch_base hm d (upper d N))
  rw [← Category.assoc,← Category.assoc (L.map (upper d N)) f,L.commute,around,center,
    ← Category.assoc,k, ← Category.assoc (branch hm d (upper d N)).left (π hm d).left,
    l,Category.assoc]

end Lifts

end Geometry

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
