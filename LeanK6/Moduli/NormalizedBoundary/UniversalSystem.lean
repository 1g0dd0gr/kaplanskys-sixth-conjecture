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

public import LeanK6.Moduli.NormalizedBoundary.UniversalGeneric
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 145000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open RootAlgebra RootAlgebra.Normalization Moduli
open scoped Classical

namespace Universal

open Pseudofunctor
open scoped Pseudofunctor.StrongTrans
variable {X : Base ⥤ᵖ Cat.{1,1}} {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]
variable {S T U V : Site}

abbrev Test (X : Base ⥤ᵖ Cat.{1,1}) (S : Site) := X.obj (.mk (op S))

abbrev res (X : Base ⥤ᵖ Cat.{1,1}) (f : T ⟶ S) : Test X S ⥤ Test X T :=
  (X.map f.op.toLoc).toFunctor

abbrev value (F : X ⟶ (roots m r).diagram) (x : Test X S) : Ambient m r S :=
  (F.app (.mk (op S))).toFunctor.obj x

abbrev change (F : X ⟶ (roots m r).diagram) (x : Test X S) (f : T ⟶ S) :
    value F ((res X f).obj x) ⟶ (value F x).restrict f :=
  (F.naturality f.op.toLoc).hom.toNatTrans.app x

structure System (F : X ⟶ (roots m r).diagram) where
  point : ∀ {S : Site} (x : Test X S), Fiber (value F x)
  agree : ∀ {S : Site} {x y : Test X S} (_ : x ⟶ y), (point x).val = (point y).val
  base : ∀ {S T : Site} (x : Test X S) (f : T ⟶ S),
    (point ((res X f).obj x)).val = (point x).val.pull f

variable {F : X ⟶ (roots m r).diagram}

theorem cell_eval {A B : Cat.{1,1}} {a b : A ⟶ B} {u v : a ⟶ b} (e : u = v) (x : A) :
    u.toNatTrans.app x = v.toNatTrans.app x := e ▸ rfl

namespace System

@[ext] theorem ext {p q : System F} (h : ∀ {S : Site} (x : Test X S),
    (p.point x).val = (q.point x).val) : p = q := by
  have e : @p.point = @q.point := funext fun _ => funext fun x => Subtype.ext (h x)
  cases p
  cases q
  congr

variable (p : System F)

def send (S : Site) : Test X S ⥤ Object m r S where
  obj x := ⟨value F x,(p.point x).val,(p.point x).property⟩
  map u := ⟨(F.app (.mk (op S))).toFunctor.map u,p.agree u⟩
  map_id x := Object.Hom.ext ((F.app (.mk (op S))).toFunctor.map_id x)
  map_comp u v := Object.Hom.ext ((F.app (.mk (op S))).toFunctor.map_comp u v)

def along (f : T ⟶ S) : res X f ⋙ p.send T ≅ p.send S ⋙ Object.pull m r f :=
  NatIso.ofComponents (fun x => asIso (show (p.send T).obj ((res X f).obj x) ⟶
    ((p.send S).obj x).restrict f from ⟨change F x f,p.base x f⟩))
    (fun u => Object.Hom.ext ((F.naturality f.op.toLoc).hom.toNatTrans.naturality u))

def lift : X ⟶ diagram m r where
  app a := (p.send a.as.unop).toCatHom
  naturality f := Cat.Hom.isoMk (p.along f.as.unop)
  naturality_naturality {u v f g} η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    rw [show η = 𝟙 f from Subsingleton.elim _ _,X.map₂_id,(diagram m r).map₂_id,
      id_whiskerRight,whiskerLeft_id,Category.id_comp,Category.comp_id]
  naturality_id u := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    exact Object.Hom.ext (cell_eval (F.naturality_id u) x)
  naturality_comp f g := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    exact Object.Hom.ext (cell_eval (F.naturality_comp f g) x)

def factor : p.lift ≫ forget m r ≅ F := by
  refine StrongTrans.isoMk (fun _ => Iso.refl _) ?_
  intro a b f
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext x
  let g := f.as.unop
  change 𝟙 _ ≫ change F x g = (𝟙 _ ≫ change F x g ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫
    (Section.pull (roots m r) g).map (𝟙 _)
  rw [(Section.pull (roots m r) g).map_id]
  simp only [Category.id_comp,Category.comp_id]
  exact (Category.comp_id _).symm

end System
end Universal

end LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
end
