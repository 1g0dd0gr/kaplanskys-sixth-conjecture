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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchSquare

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

open Framed

theorem Normal.cone {p : Framed m r S} {q : Framed m r T}
    (x : Normal p) (y : Normal q) (f : T ⟶ S) (a : p.pull f ⟶ q) :
    res f x.iso ≫ a = reset x.obj f ≫ frameHom _ _ (x.transition y f a) ≫ y.iso := by
  rw [x.transition_frame]
  simp only [Category.assoc,IsIso.inv_hom_id,Category.comp_id,IsIso.hom_inv_id_assoc]

namespace Rule
variable {A B : Atlas} (F : Rule A B m r)
  {X : Section A S} {Y : Section B S} {Z : Section (roots m r) S}

def frameArrow (p : Z.Hom (F.output X Y)) (f : T ⟶ S) (z : Z.domain f)
    (h : F.domain X Y f) :
    frame (Z.obj f z) ⟶ F.obj (X.obj f (F.left X Y f h)) (Y.obj f (F.right X Y f h)) :=
  frameHom _ _ (p.app f z h) ≫ (F.selected X Y f h).iso

theorem frameArrow_res (p : Z.Hom (F.output X Y)) (f : T ⟶ S) (z : Z.domain f)
    (h : F.domain X Y f) (g : U ⟶ T) :
    res g (F.frameArrow p f z h) ≫ F.change X Y f (F.left X Y f h) (F.right X Y f h) g =
      reset (Z.obj f z) g ≫ frameHom _ _ (Z.change f z g) ≫
        F.frameArrow p (g ≫ f) (Z.domain.downward_closed z g) ((F.domain X Y).downward_closed h g) := by
  let v := F.selected X Y (g ≫ f) ((F.domain X Y).downward_closed h g)

  have e := congrArg (frameHom _ _) (p.natural f z h g)
  rw [frameHom_comp,frameHom_comp] at e
  rw [frameArrow,frameArrow,res_comp,Category.assoc,
    (F.selected X Y f h).cone v,← Category.assoc]
  have d := congrArg (fun a => reset (Z.obj f z) g ≫ a ≫ v.iso) e
  simp only [Category.assoc] at d
  erw [reset_natural (p.app f z h) g,Category.assoc]
  exact d

end Rule

end Clutching

end LeanK6.Divisibility.RootComparison.Etale
end
