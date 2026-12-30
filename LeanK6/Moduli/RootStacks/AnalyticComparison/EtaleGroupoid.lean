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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.EtaleExtension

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

namespace Section
variable {A : Atlas} {X Y Z W : Section A S}

namespace Hom

def onCommon (p : Hom X Y) (q : Hom Y Z) : Partial X Z Y.domain where
  app f x z y := p.app f x y ≫ q.app f y z
  natural f x z y g := by
    rw [A.map_comp,Category.assoc,q.natural,← Category.assoc,p.natural,Category.assoc]

variable [A.Prestack]

def comp (p : Hom X Y) (q : Hom Y Z) : Hom X Z := (p.onCommon q).global Y.cover

theorem comp_app (p : Hom X Y) (q : Hom Y Z) (f : T ⟶ S)
    (x : X.domain f) (y : Y.domain f) (z : Z.domain f) :
    (p.comp q).app f x z = p.app f x y ≫ q.app f y z :=
  (p.onCommon q).global_app f x z Y.cover y

theorem id_comp (p : Hom X Y) : (id X).comp p = p :=
  ext fun f hx hy => ((id X).comp_app p f hx hx hy).trans (Category.id_comp _)

theorem comp_id (p : Hom X Y) : p.comp (id Y) = p :=
  ext fun f hx hy => (p.comp_app (id Y) f hx hy hy).trans (Category.comp_id _)

theorem assoc (p : Hom X Y) (q : Hom Y Z) (r : Hom Z W) :
    (p.comp q).comp r = p.comp (q.comp r) := by
  refine ext_cover (etaleTopology.intersection_covering Y.cover Z.cover) (fun f x w h => ?_)
  obtain ⟨y,z⟩ := h
  rw [(p.comp q).comp_app r f x z w,p.comp_app q f x y z,p.comp_app _ f x y w,
    q.comp_app r f y z w,Category.assoc]

theorem inv_comp (p : Hom X Y) : p.inverse.comp p = id Y :=
  ext_cover X.cover (fun f hy _ hx => (p.inverse.comp_app p f hy hx hy).trans
    (IsIso.inv_hom_id (p.app f hx hy)))

theorem comp_inv (p : Hom X Y) : p.comp p.inverse = id X :=
  ext_cover Y.cover (fun f hx _ hy => (p.comp_app p.inverse f hx hy hx).trans
    (IsIso.hom_inv_id (p.app f hx hy)))

theorem restrict_comp (p : Hom X Y) (q : Hom Y Z) (f : T ⟶ S) :
    (p.comp q).restrict f = (p.restrict f).comp (q.restrict f) :=
  ext_cover (Y.restrict f).cover (fun g x z y =>
    (p.comp_app q (g ≫ f) x y z).trans
      ((p.restrict f).comp_app (q.restrict f) g x y z).symm)

end Hom

variable [A.Prestack]

instance groupoid : Groupoid.{1} (Section A S) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  inv := Hom.inverse
  id_comp := Hom.id_comp
  comp_id := Hom.comp_id
  assoc := Hom.assoc
  inv_comp := Hom.inv_comp
  comp_inv := Hom.comp_inv

theorem app_comp (p : X ⟶ Y) (q : Y ⟶ Z) (f : T ⟶ S)
    (x : X.domain f) (y : Y.domain f) (z : Z.domain f) :
    (p ≫ q).app f x z = p.app f x y ≫ q.app f y z :=
  p.comp_app q f x y z

@[simp] theorem app_id (f : T ⟶ S) (x : X.domain f) : (𝟙 X : X ⟶ X).app f x x = 𝟙 _ := rfl

@[simp] theorem app_inv (p : X ⟶ Y) (f : T ⟶ S) (x : X.domain f) (y : Y.domain f) :
    (inv p).app f y x = inv (p.app f x y) := by
  rw [← Groupoid.inv_eq_inv]
  rfl

def pull (A : Atlas) [A.Prestack] (f : T ⟶ S) : Section A S ⥤ Section A T where
  obj X := X.restrict f
  map p := p.restrict f
  map_comp p q := p.restrict_comp q f

theorem pull_id : pull A (𝟙 S) = 𝟭 _ := rfl

theorem pull_comp (f : T ⟶ S) (g : U ⟶ T) :
    pull A (g ≫ f) = pull A f ⋙ pull A g := rfl

end Section

end LeanK6.Divisibility.RootComparison.Etale
end
