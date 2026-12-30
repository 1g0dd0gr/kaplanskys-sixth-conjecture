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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.GroupoidDiagram

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory Opposite Bicategory
open scoped CategoryTheory.Prod Classical
set_option synthInstance.maxSize 7000

universe u v

namespace Diagram

variable (F G : Base ⥤ᵖ Cat.{v,u}) {r s t w : Base}

theorem pentagon (f : r ⟶ s) (g : s ⟶ t) (h : t ⟶ w) (x : F.obj r) :
    (F.mapComp (f ≫ g) h).hom.toNatTrans.app x ≫
      (F.map h).toFunctor.map ((F.mapComp f g).hom.toNatTrans.app x) ≫
      𝟙 _ ≫ (F.mapComp g h).inv.toNatTrans.app ((F.map f).toFunctor.obj x) ≫
      (F.mapComp f (g ≫ h)).inv.toNatTrans.app x = 𝟙 _ := by
  rw [Category.id_comp]
  exact (F.map₂_associator_app f g h x).symm.trans (map₂_self F (f := f ≫ g ≫ h) (α_ f g h).hom x)

theorem triangle_left (f : r ⟶ s) (x : F.obj r) :
    (F.mapComp (𝟙 r) f).hom.toNatTrans.app x ≫
      (F.map f).toFunctor.map ((F.mapId r).hom.toNatTrans.app x) ≫ 𝟙 _ = 𝟙 _ := by
  rw [Category.comp_id]
  exact unitLeft F f x

theorem triangle_right (f : r ⟶ s) (x : F.obj r) :
    (F.mapComp f (𝟙 s)).hom.toNatTrans.app x ≫
      (F.mapId s).hom.toNatTrans.app ((F.map f).toFunctor.obj x) ≫ 𝟙 _ = 𝟙 _ := by
  rw [Category.comp_id ((F.mapId s).hom.toNatTrans.app _)]
  exact unitRight F f x

def product : Base ⥤ᵖ Cat.{v,u} :=
  pseudofunctorOfIsLocallyDiscrete (B := Base) (C := Cat.{v,u})
    (fun r => Cat.of (F.obj r × G.obj r))
    (fun f => ((F.map f).toFunctor.prod (G.map f).toFunctor).toCatHom)
    (fun r => Cat.Hom.isoMk (NatIso.prod (Cat.Hom.toNatIso (F.mapId r))
      (Cat.Hom.toNatIso (G.mapId r))))
    (fun f g => Cat.Hom.isoMk (NatIso.prod (Cat.Hom.toNatIso (F.mapComp f g))
      (Cat.Hom.toNatIso (G.mapComp f g))))
    (by
      intro r s t w f g h
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      exact CategoryTheory.Prod.hom_ext (pentagon F f g h x.1) (pentagon G f g h x.2))
    (by
      intro r s f
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      exact CategoryTheory.Prod.hom_ext (triangle_left F f x.1) (triangle_left G f x.2))
    (by
      intro r s f
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      exact CategoryTheory.Prod.hom_ext (triangle_right F f x.1) (triangle_right G f x.2))

theorem product_groupoids (p : Groupoids F) (q : Groupoids G) : Groupoids (product F G) := by
  intro r
  change IsGroupoid (F.obj r × G.obj r)
  constructor
  intro x y f
  exact (isIso_prod_iff _ _ (f := f)).mpr ⟨(p r).all_isIso f.1,(q r).all_isIso f.2⟩

end Diagram

end LeanK6.Divisibility.Algebraic.Fibered
end

