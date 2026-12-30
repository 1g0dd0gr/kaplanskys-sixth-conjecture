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

public import LeanK6.Moduli.RootStacks.Ratios.ResDiagram

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12500
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory Opposite Bicategory Algebraic.Fibered RootComparison.Etale

variable {m r : ℕ} {S T U V : Site}


namespace Line
variable [Fact (2 ≤ m)] [NeZero r]
variable {X Y Z : Roots m r S}

def Vertical (p : X ⟶ Y) : Prop := IdentityOn p.right

namespace Vertical

theorem unique {p q : X ⟶ Y} (hp : Vertical p) (hq : Vertical q) : p = q := by
  obtain ⟨_,hp⟩ := hp
  obtain ⟨_,hq⟩ := hq
  exact root_ext (hp.trans hq.symm)

theorem id (X : Roots m r S) : Vertical (𝟙 X) := ⟨rfl,rfl⟩

theorem comp {p : X ⟶ Y} {q : Y ⟶ Z} (hp : Vertical p) (hq : Vertical q) :
    Vertical (p ≫ q) := by
  obtain ⟨a,hp⟩ := hp
  obtain ⟨b,hq⟩ := hq
  refine ⟨a.trans b,?_⟩
  change p.right ≫ q.right = _
  rw [hp,hq,eqToHom_trans]

theorem pull {p : X ⟶ Y} (hp : Vertical p) (f : T ⟶ S) :
    Vertical ((restrictRoots m r f).map p) := by
  obtain ⟨a,hp⟩ := hp
  let G := Section.pull (atlas m) f
  refine ⟨congrArg G.obj a,?_⟩
  change G.map p.right = _
  rw [hp,eqToHom_map]

theorem one (Z : Roots m r S) : Vertical ((idIso m r S).hom.app Z) := ⟨rfl,rfl⟩

theorem twice (Z : Roots m r S) (f : T ⟶ S) (g : U ⟶ T) :
    Vertical ((compIso m r f g).hom.app Z) := ⟨rfl,rfl⟩

theorem problem {A B : LineBundleRootData m r S} (p : A ⟶ B) (h : IdentityOn p.right) :
    Vertical ((sheafBase m r S).map p) := h

theorem toChart (Z : LineBundleRootData m r S) (f : T ⟶ S) :
    Vertical ((sheafRes m r f).hom.app Z) := ⟨rfl,rfl⟩

theorem interpret_vertical (X : Section (roots m r) S) (f : T ⟶ S) :
    Vertical ((sheafBase m r T).map ((interpretRes m r f).hom.app X)) := by
  apply problem
  unfold interpretRes
  apply plainNat_right

theorem compose_vertical (X : Section (roots m r) S) (f : T ⟶ S) :
    Vertical ((composeSquare (interpretRes m r f) (sheafRes m r f)).hom.app X) := by
  rw [composeSquare_app]
  exact (interpret_vertical X f).comp (toChart ((interpret m r S).obj X) f)

theorem classify (X : Section (roots m r) S) (f : T ⟶ S) :
    Vertical ((classifyRes m r f).hom.app X) :=
  compose_vertical X f

end Vertical
end Line

end LeanK6.Divisibility.RootAlgebra.Ratios
end
