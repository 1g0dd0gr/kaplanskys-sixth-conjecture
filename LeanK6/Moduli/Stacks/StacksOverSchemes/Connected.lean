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

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory Topology Filter
open scoped CategoryTheory.Prod Classical
set_option synthInstance.maxSize 7000

universe u v

variable {A D : Presentation} {Z : Space.{u,v}} {ι : Type}
    {U : ι → Affine} (a : ∀ i, Family Z (U i)) (F : Family Z (A.U.prod D.U))
    {W : ι → Affine} (p : ∀ i, Regular (W i) (A.U.prod D.U)) (z : ∀ i, Regular (W i) (U i))

theorem connected_surjective
    (smooth : ∀ i, Smooth (W i) (A.dim+D.dim)) (etale : ∀ i, Etale (p i))
    (lift : ∀ i, Nonempty (Lift (a i) F (p i) (z i)))
    (cover : ∀ x : (A.U.prod D.U).C, ∃ i w, (p i).map w = x)
    (disjoint : ∀ i j (x : (U i).C) (y : (U j).C), ((a i).obj x ⟶ (a j).obj y) → i = j)
    (arrows : ∀ (g : A.R.C) (h : D.R.C),
      Nonempty (F.obj (Affine.pair (A.s.map g) (D.s.map h)) ⟶
        F.obj (Affine.pair (A.t.map g) (D.t.map h))))
    (na : Nonempty A.Obj) (nd : Nonempty D.Obj)
    (ca : ∀ x y : A.Obj, Nonempty (A.atlas.vertex x ⟶ A.atlas.vertex y))
    (cd : ∀ x y : D.Obj, Nonempty (D.atlas.vertex x ⟶ D.atlas.vertex y)) :
    ∃ i, Function.Surjective (p i).map := by
  let t (x : (A.U.prod D.U).C) := (cover x).choose
  let w (x : (A.U.prod D.U).C) : (W (t x)).C := (cover x).choose_spec.choose
  have e (x : (A.U.prod D.U).C) : (p (t x)).map (w x) = x := (cover x).choose_spec.choose_spec
  let b (x : (A.U.prod D.U).C) : (a (t x)).obj ((z (t x)).map (w x)) ⟶ F.obj x :=
    (lift (t x)).some.app (w x) ≫ eqToHom (congrArg F.obj (e x))
  have label (i : ι) (u : (W i).C) : t ((p i).map u) = i :=
    disjoint _ _ _ _ (b _ ≫ inv ((lift i).some.app u))
  have near : IsLocallyConstant t := by
    refine (IsLocallyConstant.iff_eventually_eq t).mpr fun x => ?_
    let r := (etale (t x)).branch (smooth (t x)) (A.objects.prod D.objects) (w x)
    have h : x ∈ r.e.target := Eq.mp (congrArg (· ∈ r.e.target) (e x)) r.target
    filter_upwards [r.e.open_target.eventually_mem h] with y hy
    exact (congrArg t (r.right hy).symm).trans (label _ _)
  have jump (g : A.R.C) (h : D.R.C) :
      t (Affine.pair (A.s.map g) (D.s.map h)) = t (Affine.pair (A.t.map g) (D.t.map h)) :=
    disjoint _ _ _ _ (b _ ≫ (arrows g h).some ≫ inv (b _))
  let x := Affine.pair (A.point na.some) (D.point nd.some)
  refine ⟨t x,fun y => ?_⟩
  rw [Tag.constant near jump ca cd x y]
  exact ⟨w y,e y⟩

end LeanK6.Divisibility.Algebraic.Fibered
end

