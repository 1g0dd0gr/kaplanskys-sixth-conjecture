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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Refine
public import LeanK6.Moduli.Stacks.EtaleCharts.Prod

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory
open scoped CategoryTheory.Prod Classical
set_option synthInstance.maxSize 7000

universe u v

variable {A D B : Presentation} {X Y Z : Space.{u,v}}
    {K L : Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]

namespace PairMap

variable (F : PairMap X Y Z) (a : Chart A X) (b : Chart D Y) (c : Chart B Z)
    (R : Cover c.atlas (F.pair a.atlas b.atlas) (A.dim + D.dim))

theorem image_comp (x y z : R.W.Pt K) (r s : A.R.Pt K) (t q : D.R.Pt K)
    (ha : A.t.app r = A.s.app s) (hd : D.t.app t = D.s.app q)
    (h : Affine.pair (A.s.app r) (D.s.app t) = R.p.app x)
    (k : Affine.pair (A.t.app r) (D.t.app t) = R.p.app y)
    (l : Affine.pair (A.s.app s) (D.s.app q) = R.p.app y)
    (m : Affine.pair (A.t.app s) (D.t.app q) = R.p.app z) :
    F.image a b c R ⟨x,z,A.mul r s ha,D.mul t q hd,ArrowTable.source_mul ha hd h,
      ArrowTable.target_mul ha hd m⟩ =
      F.image a b c R ⟨x,y,r,t,h,k⟩ ≫ F.image a b c R ⟨y,z,s,q,l,m⟩ := by
  dsimp only [image]
  have e := a.decode_comp r s (congrArg Affine.left h) (congrArg Affine.left k)
    (congrArg Affine.left l) (congrArg Affine.left m)
  have d := b.decode_comp t q (congrArg Affine.right h) (congrArg Affine.right k)
    (congrArg Affine.right l) (congrArg Affine.right m)
  erw [e,d,← (F.map K).map_comp]
  rfl

theorem laws (K : Type) [CommRing K] [Algebra ℂ K] :
    NaturalFunctorLaws R.z.toNatural (F.arrows a b c R) K where
  source _ _ _ _ _ _ := c.s _
  target _ _ _ _ _ _ := c.t _
  unit := F.unit_arrow a b c R
  comp x y z r s t q ha hd h k l m := by
    dsimp only [NaturalArrow.app,arrows,arrow]
    rw [F.image_comp a b c R x y z r s t q ha hd h k l m,R.iso.comp,c.encode_comp]

def representation : NaturalMorphism A D B where
  W := R.W
  hW := R.smooth
  p := R.p
  hp := R.etale
  cover := R.surj
  z := R.z.toNatural
  r := F.arrows a b c R
  laws := F.laws a b c R

def present : Morphism A D B where
  W := R.W
  hW := R.smooth
  p := R.p
  hp := R.etale
  cover := R.surj
  z := R.z
  r := (F.arrows a b c R).table
  laws K _ _ := by
    apply FunctorLaws.iff_natural.mpr
    rw [NaturalArrow.table_toNatural]
    exact F.laws a b c R K

theorem present_natural :
    (F.present a b c R).toNatural = F.representation a b c R := by
  simp only [present,Morphism.toNatural,representation,NaturalArrow.table_toNatural]

theorem present_arrow (w : RefinedArrow A D R.p K) :
    (F.present a b c R).r.app w.u w.v w.a w.d w.source w.target =
      c.encode (R.iso.conjugate (u:=w.u) (v:=w.v) (F.image a b c R w)) :=
  (F.arrows a b c R).table_app w.u w.v w.a w.d w.source w.target

def data (h : Covers c.atlas) : Cover c.atlas (F.pair a.atlas b.atlas) (A.dim + D.dim) :=
  (h _ _ (A.objects.prod D.objects) _).some

def realize (h : Covers c.atlas) : Morphism A D B :=
  F.present a b c (F.data a b c h)

end PairMap

end LeanK6.Divisibility.Algebraic.Fibered
end
