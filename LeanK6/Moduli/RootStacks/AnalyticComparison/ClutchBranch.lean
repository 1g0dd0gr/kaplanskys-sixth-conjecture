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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchAlgebraic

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

open scoped CategoryTheory.Prod
namespace Branch

universe u v

variable {A D B : Algebraic.Presentation} {X Y Z : Algebraic.Fibered.Space.{u,v}}
  (F : PairMap X Y Z) (a : Algebraic.Fibered.Chart A X) (b : Algebraic.Fibered.Chart D Y) (c : Algebraic.Fibered.Chart B Z)
  (R : Algebraic.Fibered.Cover c.atlas (F.pair a.atlas b.atlas) (A.dim + D.dim))
  {i j x y : A.Obj × D.Obj}

abbrev sheet (h : x ∈ (F.present a b c R).U i) : R.W.C :=
  (F.present a b c R).sectionAt i ⟨x,h⟩

theorem section_eq (h : x ∈ (F.present a b c R).U i) :
    R.p.map (sheet F a b c R h) = Morphism.base A D x :=
  (F.present a b c R).section_eq h

def identify (h : x ∈ (F.present a b c R).U i) :
    c.points.obj ((F.present a b c R).obj i ⟨x,h⟩) ⟶
      (a.points.prod b.points ⋙ F.map ℂ).obj x :=
  R.iso.app (sheet F a b c R h) ≫
    eqToHom (congrArg (F.pair a.atlas b.atlas).obj (section_eq F a b c R h))

def pair (h : x ∈ (F.present a b c R).U i) (k : y ∈ (F.present a b c R).U j)
    (r : x ⟶ y) : RefinedArrow A D R.p ℂ :=
  let f := F.present a b c R
  ⟨sheet F a b c R h,sheet F a b c R k,A.raw r.1,D.raw r.2,f.start h r,f.stop k r⟩

variable (h : x ∈ (F.present a b c R).U i) (k : y ∈ (F.present a b c R).U j) (r : x ⟶ y)

theorem decode :
    c.points.map ((F.present a b c R).arrow h k r) =
      R.iso.conjugate (u:=sheet F a b c R h) (v:=sheet F a b c R k)
        (F.image a b c R (pair F a b c R h k r)) := by
  let f := F.present a b c R
  apply c.encode_injective
  exact (c.encode_decode _ (B.raw_s (f.arrow h k r)) (B.raw_t (f.arrow h k r))).trans
    (F.present_arrow a b c R (pair F a b c R h k r))

theorem square :
    F.image a b c R (pair F a b c R h k r) ≫
        eqToHom (congrArg (F.pair a.atlas b.atlas).obj (section_eq F a b c R k)) =
      eqToHom (congrArg (F.pair a.atlas b.atlas).obj (section_eq F a b c R h)) ≫
        (a.points.prod b.points ⋙ F.map ℂ).map r :=
  F.change_point a b _ _ (pair F a b c R h k r).source (pair F a b c R h k r).target
    (section_eq F a b c R h) (section_eq F a b c R k)

theorem natural :
    c.points.map ((F.present a b c R).arrow h k r) ≫ identify F a b c R k =
      identify F a b c R h ≫ (a.points.prod b.points ⋙ F.map ℂ).map r := by
  rw [decode,Lift.conjugate,identify,identify]
  simp only [Category.assoc,IsIso.inv_hom_id_assoc,square]

end Branch

end Clutching

end LeanK6.Divisibility.RootComparison.Etale
end
