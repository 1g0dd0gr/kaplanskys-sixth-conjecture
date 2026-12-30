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

public import LeanK6.Moduli.NormalizedBoundary.Equations

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 130000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open RootAlgebra RootAlgebra.Normalization Moduli
open scoped Classical
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]
variable {S T U V : Site}

structure Object (m r : ℕ) [Fact (2 ≤ m)] (S : Site) where
  obj : Ambient m r S
  components : Components (Cut m) S.unop
  equation : Equations obj components

namespace Object

def point (X : Object m r S) : Fiber X.obj := ⟨X.components,X.equation⟩

def restrict (X : Object m r S) (f : T ⟶ S) : Object m r T :=
  ⟨X.obj.restrict f,X.components.pull f,Equations.restrict f X.equation⟩

structure Hom (X Y : Object m r S) where
  map : X.obj ⟶ Y.obj
  agree : X.components = Y.components

namespace Hom

@[ext] theorem ext {X Y : Object m r S} {f g : Hom X Y} (h : f.map = g.map) : f = g := by
  cases f
  cases g
  congr

end Hom

instance groupoid : Groupoid.{1} (Object m r S) where
  Hom := Hom
  id X := ⟨𝟙 X.obj,rfl⟩
  comp f g := ⟨f.map ≫ g.map,f.agree.trans g.agree⟩
  inv f := ⟨Groupoid.inv f.map,f.agree.symm⟩
  id_comp f := Hom.ext (Category.id_comp f.map)
  comp_id f := Hom.ext (Category.comp_id f.map)
  assoc f g h := Hom.ext (Category.assoc f.map g.map h.map)
  inv_comp f := Hom.ext (Groupoid.inv_comp f.map)
  comp_inv f := Hom.ext (Groupoid.comp_inv f.map)

def pull (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] (f : T ⟶ S) : Object m r S ⥤ Object m r T where
  obj X := X.restrict f
  map u := ⟨u.map.restrict f,congrArg (·.pull f) u.agree⟩
  map_id _ := rfl
  map_comp u v := Hom.ext (u.map.restrict_comp v.map f)

def forget (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] (S : Site) : Object m r S ⥤ Ambient m r S where
  obj X := X.obj
  map u := u.map
  map_id _ := rfl
  map_comp _ _ := rfl

instance faithful : (forget m r S).Faithful where
  map_injective := Hom.ext

theorem forget_pull (f : T ⟶ S) : pull m r f ⋙ forget m r T = forget m r S ⋙ Section.pull _ f :=
  rfl

theorem map_eqToHom {X Y : Object m r S} (e : X = Y) :
    (eqToHom e : X ⟶ Y).map = eqToHom (congrArg obj e) := by
  subst Y
  rfl

end Object

open Pseudofunctor

def diagram (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] : Base ⥤ᵖ Cat.{1,1} :=
  pseudofunctorOfIsLocallyDiscrete (B:=Base) (C:=Cat.{1,1})
    (fun S => Cat.of (Object m r S.as.unop))
    (fun f => (Object.pull m r f.as.unop).toCatHom)
    (fun _ => Iso.refl _) (fun _ _ => Iso.refl _)
    (by intros; apply Cat.Hom₂.ext; apply NatTrans.ext; funext x; simp; exact (Category.id_comp _).trans (Category.id_comp _))
    (by intros; apply Cat.Hom₂.ext; apply NatTrans.ext; funext x; simp; rfl)
    (by intros; apply Cat.Hom₂.ext; apply NatTrans.ext; funext x; simp; rfl)

theorem groupoids (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] : Diagram.Groupoids (diagram m r) := by
  apply Diagram.of_isIso
  intro S X Y f
  suffices ∀ {A B : Object m r S.as.unop} (u : A ⟶ B), IsIso u from this f
  intros
  infer_instance

end LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
end
