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

public import LeanK6.Moduli.Stacks.StackMaps.Objects

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic
open Set Filter Topology
open scoped ContDiff

theorem ArrowTable.congr {A D Z : Presentation} {W : Affine} {p : Regular W (A.U.prod D.U)}
    (r : ArrowTable A D Z W p) {u v : W.C} {a b : A.R.C} {d e : D.R.C}
    {h k l m} (ha : a = b) (hd : d = e) :
    r.app u v a d h k = r.app u v b e l m := by
  subst b e
  rfl

open CategoryTheory
open scoped CategoryTheory.Prod

namespace Morphism

variable {A D Z : Presentation} (f : Morphism A D Z)
  {i j l x y z : A.Obj × D.Obj}

theorem start (h : x ∈ f.U i) (a : x ⟶ y) :
    Affine.pair (A.s.map (A.raw a.1)) (D.s.map (D.raw a.2)) =
      f.p.map (f.sectionAt i ⟨x,h⟩) := by
  rw [f.section_eq h,A.raw_s,D.raw_s,base_eq]

theorem stop (k : y ∈ f.U j) (a : x ⟶ y) :
    Affine.pair (A.t.map (A.raw a.1)) (D.t.map (D.raw a.2)) =
      f.p.map (f.sectionAt j ⟨y,k⟩) := by
  rw [f.section_eq k,A.raw_t,D.raw_t,base_eq]

def arrow (h : x ∈ f.U i) (k : y ∈ f.U j) (a : x ⟶ y) :
    f.obj i ⟨x,h⟩ ⟶ f.obj j ⟨y,k⟩ :=
  Z.arrow (f.r.app (f.sectionAt i ⟨x,h⟩) (f.sectionAt j ⟨y,k⟩)
    (A.raw a.1) (D.raw a.2) (f.start h a) (f.stop k a))
    ((f.laws ℂ).source _ _ _ _ _ _) ((f.laws ℂ).target _ _ _ _ _ _)

theorem unit (h : x ∈ f.U i) : f.arrow h h (𝟙 x) = 𝟙 _ := by
  apply Subtype.ext
  refine Eq.trans ?_ ((f.laws ℂ).unit (f.sectionAt i ⟨x,h⟩))
  refine f.r.congr (h:=f.start h (𝟙 x)) (k:=f.stop h (𝟙 x)) ?_ ?_
  · change A.identity (A.point x.1) = A.identity (Affine.left (f.p.map (f.sectionAt i ⟨x,h⟩)))
    rw [f.section_eq h,base_eq,Affine.left_pair]
  · change D.identity (D.point x.2) = D.identity (Affine.right (f.p.map (f.sectionAt i ⟨x,h⟩)))
    rw [f.section_eq h,base_eq,Affine.right_pair]

theorem comp (h : x ∈ f.U i) (k : y ∈ f.U j) (m : z ∈ f.U l) (a : x ⟶ y) (b : y ⟶ z) :
    f.arrow h m (a ≫ b) = f.arrow h k a ≫ f.arrow k m b := by
  apply Subtype.ext
  exact (f.laws ℂ).comp (f.sectionAt i ⟨x,h⟩) (f.sectionAt j ⟨y,k⟩) (f.sectionAt l ⟨z,m⟩)
    (A.raw a.1) (A.raw b.1) (D.raw a.2) (D.raw b.2)
    ((A.raw_t a.1).trans (A.raw_s b.1).symm) ((D.raw_t a.2).trans (D.raw_s b.2).symm)
    (f.start h a) (f.stop k a) (f.start k b) (f.stop m b)

end Morphism
end LeanK6.Divisibility.Algebraic
end
