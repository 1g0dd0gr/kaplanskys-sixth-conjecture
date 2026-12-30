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

public import LeanK6.Moduli.Stacks.Uniformization.AnalyticModel

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Uniformization
open CategoryTheory Orbifold
open LeanK6.PeriodMaps.Harmonic

universe u v r s p q w
variable {X : Type u} [Groupoid.{v} X] {Z : Type r} [Groupoid.{s} Z]

universe x y z b

namespace Model

variable {X' : Type x} [Groupoid.{y} X'] {Z' : Type z} [Groupoid.{b} Z']
    (A : Model X) (p : X ≌ X')

def change : Model X' where
  I := A.I
  chart := A.chart
  normal := A.normal
  proj i := A.proj i ⋙ p.functor
  full i := by
    have := A.full i
    infer_instance
  covers t := by
    obtain ⟨i,w,⟨a⟩⟩ := A.covers (p.inverse.obj t)
    exact ⟨i,w,⟨p.functor.map a ≫ p.counitIso.hom.app t⟩⟩

namespace Slice

variable {A} {B : Model Z} {f : X ⥤ Z} (h : A.Slice B f)
    (q : Z ≌ Z') {g : X' ⥤ Z'} (α : f ⋙ q.functor ⟶ p.functor ⋙ g)

def change : (A.change p).Slice (B.change q) g := fun i => {
  target := (h i).target
  map := (h i).map
  analytic := (h i).analytic
  square := by
    let t : (h i).map ⋙ (B.proj (h i).target ⋙ q.functor) ⟶ A.proj i ⋙ (f ⋙ q.functor) :=
      Functor.whiskerRight (h i).square q.functor
    exact t ≫ Functor.whiskerLeft (A.proj i) α }

theorem evaluate_change (E : LocalSystem Z') (s : E.Semisimple)
    (t : (E.pull q.functor).Semisimple) (a : E.H) (i : A.I) (x : (A.chart i).Orb)
    (v : (A.normal i).E) :
    ((change p h q α).pull E s a i).val x v =
      E.parallel (α.app ((A.proj i).obj x))
        ((h.pull (E.pull q.functor) t (E.pullH q.functor a) i).val x v) := by
  obtain ⟨c,rfl⟩ := E.class_surjective a
  let j := (h i).target
  let w := ((h i).analytic.restriction ((E.pull q.functor).pull (B.proj j))
    (B.part _ t j) ((E.pull q.functor).pullH (B.proj j) (E.pullH q.functor (E.classOf c)))).val x v
  change E.parallel (q.functor.map ((h i).square.app x) ≫ α.app ((A.proj i).obj x)) w =
    E.T _ ((E.pull q.functor).parallel ((h i).square.app x) w)
  rw [E.parallel_comp]
  apply congrArg
  change E.T (Groupoid.inv (q.functor.map ((h i).square.app x))) w =
    E.T (q.functor.map (Groupoid.inv ((h i).square.app x))) w
  rw [Groupoid.inv_eq_inv,Groupoid.inv_eq_inv,Functor.map_inv]

end Slice

end Model

end LeanK6.Divisibility.Uniformization
end
