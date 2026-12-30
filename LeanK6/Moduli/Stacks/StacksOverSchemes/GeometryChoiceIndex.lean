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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.ConnectedTag
public import LeanK6.Moduli.Stacks.StacksOverSchemes.Geometry

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory
set_option synthInstance.maxSize 7000

universe u v
open Topology Set Filter Orbifold.Coproduct

variable {X : Space.{u,v}}

namespace Geometry

variable (G H : Geometry X)

theorem connected_cover (i : G.I) :
    ∃ j : H.I, Nonempty (Cover (H.chart j).a (G.chart i).a (G.chart i).dim) := by
  let A := (G.chart i).presentation
  obtain ⟨V,v⟩ := H.covers.lifts (G.chart i).objects (G.chart i).a
  let t (x : A.U.C) := (V.cover x).choose
  let w (x : A.U.C) : (V.W (t x)).C := (V.cover x).choose_spec.choose
  have e (x : A.U.C) : (V.p (t x)).map (w x) = x := (V.cover x).choose_spec.choose_spec
  let b (x : A.U.C) : (H.chart (t x)).a.obj ((V.z (t x)).map (w x)) ⟶ (G.chart i).a.obj x :=
    (v (t x)).some.app (w x) ≫ eqToHom (congrArg (G.chart i).a.obj (e x))
  have label (j : H.I) (u : (V.W j).C) : t ((V.p j).map u) = j :=
    H.disjoint _ _ _ _ (b _ ≫ inv ((v j).some.app u))
  have near : IsLocallyConstant t := by
    refine (IsLocallyConstant.iff_eventually_eq t).mpr fun x => ?_
    let r := (V.etale (t x)).branch (V.smooth (t x)) A.objects (w x)
    have m : x ∈ r.e.target := Eq.mp (congrArg (· ∈ r.e.target) (e x)) r.target
    filter_upwards [r.e.open_target.eventually_mem m] with y hy
    exact (congrArg t (r.right hy).symm).trans (label _ _)
  have jump {x y : A.Obj} (g : x ⟶ y) : t (A.point x) = t (A.point y) :=
    H.disjoint _ _ _ _ (b _ ≫ (G.chart i).chart.decode (A.raw g) (A.raw_s g) (A.raw_t g) ≫
      inv (b _))
  let x := (G.inhabited i).some
  have onto : Function.Surjective (V.p (t (A.point x))).map := by
    intro y
    have h : t (A.point x) = t y :=
      Tag.along (A:=A.atlas) (near.comp_continuous A.point.continuous) jump
        (G.connected i x (A.point.symm y)).some
    rw [h]
    exact ⟨w y,e y⟩
  exact ⟨_,⟨⟨_,V.smooth _,_,V.etale _,onto,V.z _,(v _).some⟩⟩⟩

def tag (i : G.I) : H.I := (G.connected_cover H i).choose

def coverTo (i : G.I) :
    Cover (H.chart (G.tag H i)).a (G.chart i).a (G.chart i).dim :=
  (G.connected_cover H i).choose_spec.some

theorem tag_eq {i : G.I} {j : H.I} :
    G.tag H i = j ↔ ∃ x : (G.chart i).U.C, ∃ y : (H.chart j).U.C,
      Nonempty ((G.chart i).a.obj x ⟶ (H.chart j).a.obj y) := by
  let R := G.coverTo H i
  constructor
  · rintro rfl
    let x := (G.chart i).presentation.point (G.inhabited i).some
    obtain ⟨u,_⟩ := R.surj x
    exact ⟨R.p.map u,R.z.map u,⟨inv (R.iso.app u)⟩⟩
  · rintro ⟨x,y,⟨g⟩⟩
    obtain ⟨u,h⟩ := R.surj x
    exact H.disjoint _ _ (R.z.map u) y
      (R.iso.app u ≫ eqToHom (congrArg (G.chart i).a.obj h) ≫ g)

theorem tag_back (i : G.I) : H.tag G (G.tag H i) = i := by
  obtain ⟨x,y,⟨g⟩⟩ := (G.tag_eq H (i:=i)).mp rfl
  exact (H.tag_eq G).mpr ⟨y,x,⟨inv g⟩⟩

def indexEquiv : G.I ≃ H.I where
  toFun := G.tag H
  invFun := H.tag G
  left_inv := G.tag_back H
  right_inv := H.tag_back G

def coverFrom (i : G.I) :
    Cover (G.chart i).a (H.chart (G.tag H i)).a (H.chart (G.tag H i)).dim := by
  have r := H.coverTo G (G.tag H i)
  rw [G.tag_back H] at r
  exact r

end Geometry

end LeanK6.Divisibility.Algebraic.Fibered
end
