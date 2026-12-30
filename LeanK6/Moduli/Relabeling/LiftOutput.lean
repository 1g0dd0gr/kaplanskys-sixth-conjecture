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

public import LeanK6.Moduli.Relabeling.LiftSquare

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 68000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.LabelAction
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open LeanK6.Divisibility Algebraic RootComparison.Etale RootComparison.Etale.Clutching
open scoped Classical

variable {S T U V : Site}

open Clutching.Framed
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

namespace Action
variable (F : Action m r)

variable {x y : Local m r S} {x' y' : Local m r T}

theorem normalize {p : Clutching.Normal ((F.atLocal S).obj x)} {q : Clutching.Normal ((F.atLocal T).obj x')}
    (f : T ⟶ S) (a : x.pull f ⟶ x') :
    F.Square (x:=x) (y:=p.obj) (x':=x') (y':=q.obj) (inv p.iso) (inv q.iso) f a
      (p.transition q f (F.step (x:=x) f a)) := by
  rw [Square,base,Clutching.Normal.transition_frame,IsIso.hom_inv_id_assoc,res_inv,IsIso.inv_hom_id_assoc]

variable (X Y : Section (roots m r) S)

theorem input (f : T ⟶ S) (h : ((F.lift S).obj X).domain f) : X.domain f :=
  F.rule.left X X f h

def link (f : T ⟶ S) (h : ((F.lift S).obj X).domain f) :
    F.Link (X.obj f (F.input X f h)) (((F.lift S).obj X).obj f h) :=
  inv (F.rule.selected X X f h).iso

theorem link_change (f : T ⟶ S) (h : ((F.lift S).obj X).domain f) (g : U ⟶ T) :
    F.Square (F.link X f h)
      (F.link X (g ≫ f) (((F.lift S).obj X).domain.downward_closed h g))
      g (X.change f (F.input X f h) g) (((F.lift S).obj X).change f h g) :=
  F.normalize (x:=X.obj f (F.input X f h)) (p:=F.rule.selected X X f h)
    (q:=F.rule.selected X X (g ≫ f) (((F.lift S).obj X).domain.downward_closed h g))
    g (X.change f (F.input X f h) g)

theorem link_map (a : X ⟶ Y) (f : T ⟶ S) (h : ((F.lift S).obj X).domain f)
    (k : ((F.lift S).obj Y).domain f) :
    F.Square (F.link X f h) (F.link Y f k) (𝟙 T)
      (a.app f (F.input X f h) (F.input Y f k)) (((F.lift S).map a).app f h k) := by
  let p := F.rule.selected X X f h
  let q := F.rule.selected Y Y f k
  let b := a.app f (F.input X f h) (F.input Y f k)
  have t := F.normalize (x:=X.obj f (F.input X f h)) (x':=Y.obj f (F.input Y f k))
    (p:=p) (q:=q) (𝟙 T) b
  rw [step,show eqToHom (F.atLocal_pull (𝟙 T) (X.obj f (F.input X f h))) = 𝟙 _ from rfl,
    Category.id_comp] at t
  exact t

end Action

end LeanK6.Divisibility.RootAlgebra.LabelAction
end

