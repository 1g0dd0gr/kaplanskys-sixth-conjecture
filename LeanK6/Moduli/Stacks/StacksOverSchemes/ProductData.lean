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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.StackOnSite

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

universe u v t

open Opposite Bicategory Pseudofunctor
open scoped CategoryTheory.Prod Classical

namespace Diagram.ProductData

variable (F G : Base ⥤ᵖ Cat.{v,u})

theorem mapComp_hom {r s t : Base} (a : r ⟶ s) (b : s ⟶ t) (c : r ⟶ t)
    (h : a ≫ b = c) (x : (product F G).obj r) :
    ((product F G).mapComp' a b c h).hom.toNatTrans.app x =
      (F.mapComp' a b c h).hom.toNatTrans.app x.1 ×ₘ
        (G.mapComp' a b c h).hom.toNatTrans.app x.2 := by
  subst c
  rw [mapComp'_eq_mapComp,mapComp'_eq_mapComp,mapComp'_eq_mapComp]
  rfl

theorem mapComp_inv {r s t : Base} (a : r ⟶ s) (b : s ⟶ t) (c : r ⟶ t)
    (h : a ≫ b = c) (x : (product F G).obj r) :
    ((product F G).mapComp' a b c h).inv.toNatTrans.app x =
      (F.mapComp' a b c h).inv.toNatTrans.app x.1 ×ₘ
        (G.mapComp' a b c h).inv.toNatTrans.app x.2 := by
  subst c
  rw [mapComp'_eq_mapComp,mapComp'_eq_mapComp,mapComp'_eq_mapComp]
  rfl

open LocallyDiscreteOpToCat

theorem pull_pair {S T Y W : Site} {x : (product F G).obj (.mk (op S))}
    {y : (product F G).obj (.mk (op T))} {p : Y ⟶ S} {q : Y ⟶ T}
    (r : ((product F G).map p.op.toLoc).toFunctor.obj x ⟶
        ((product F G).map q.op.toLoc).toFunctor.obj y)
    (a : W ⟶ Y) (b : W ⟶ S) (c : W ⟶ T) (h : a ≫ p = b) (k : a ≫ q = c) :
    pullHom (F := product F G) r a b c h k =
      pullHom (F := F) (M₁ := x.1) (M₂ := y.1) (f₁ := p) (f₂ := q) r.1 a b c h k ×ₘ
      pullHom (F := G) (M₁ := x.2) (M₂ := y.2) (f₁ := p) (f₂ := q) r.2 a b c h k := by
  unfold pullHom
  rw [mapComp_hom,mapComp_inv]
  rfl

variable {ι : Type t} {S : Site} {U : ι → Site} {f : ∀ i, U i ⟶ S}

def first (D : (product F G).DescentData f) : F.DescentData f where
  obj i := (D.obj i).1
  hom _ q _ _ p r hp hr := (D.hom q p r hp hr).1
  pullHom_hom _ _ g q q' hq _ _ p r hp hr gp gr hgp hgr := by
    have k := D.pullHom_hom g q q' hq p r hp hr gp gr hgp hgr
    rw [pull_pair] at k
    exact congrArg Prod.fst k
  hom_self _ q _ g h := congrArg Prod.fst (D.hom_self q g h)
  hom_comp _ q _ _ _ p r s hp hr hs := congrArg Prod.fst (D.hom_comp q p r s hp hr hs)

def second (D : (product F G).DescentData f) : G.DescentData f where
  obj i := (D.obj i).2
  hom _ q _ _ p r hp hr := (D.hom q p r hp hr).2
  pullHom_hom _ _ g q q' hq _ _ p r hp hr gp gr hgp hgr := by
    have k := D.pullHom_hom g q q' hq p r hp hr gp gr hgp hgr
    rw [pull_pair] at k
    exact congrArg Prod.snd k
  hom_self _ q _ g h := congrArg Prod.snd (D.hom_self q g h)
  hom_comp _ q _ _ _ p r s hp hr hs := congrArg Prod.snd (D.hom_comp q p r s hp hr hs)

def pair (D : F.DescentData f) (E : G.DescentData f) : (product F G).DescentData f where
  obj i := (D.obj i,E.obj i)
  hom _ q _ _ p r hp hr := D.hom q p r hp hr ×ₘ E.hom q p r hp hr
  pullHom_hom _ _ g q q' hq _ _ p r hp hr gp gr hgp hgr := by
    rw [pull_pair]
    exact Prod.ext (D.pullHom_hom g q q' hq p r hp hr gp gr hgp hgr)
      (E.pullHom_hom g q q' hq p r hp hr gp gr hgp hgr)
  hom_self _ q _ g h := Prod.ext (D.hom_self q g h) (E.hom_self q g h)
  hom_comp _ q _ _ _ p r s hp hr hs :=
    Prod.ext (D.hom_comp q p r s hp hr hs) (E.hom_comp q p r s hp hr hs)

variable (f)

def combine : F.DescentData f × G.DescentData f ⥤ (product F G).DescentData f where
  obj D := pair F G D.1 D.2
  map φ := {
    hom i := φ.1.hom i ×ₘ φ.2.hom i
    comm _ q _ _ p r hp hr := Prod.ext (φ.1.comm q p r hp hr) (φ.2.comm q p r hp hr) }
  map_id _ := rfl
  map_comp _ _ := rfl

def separate : (product F G).DescentData f ⥤ F.DescentData f × G.DescentData f where
  obj D := (first F G D,second F G D)
  map φ := (
    { hom i := (φ.hom i).1
      comm _ q _ _ p r hp hr := congrArg Prod.fst (φ.comm q p r hp hr) },
    { hom i := (φ.hom i).2
      comm _ q _ _ p r hp hr := congrArg Prod.snd (φ.comm q p r hp hr) })
  map_id _ := rfl
  map_comp _ _ := rfl

def equivalence : F.DescentData f × G.DescentData f ≌ (product F G).DescentData f where
  functor := combine F G f
  inverse := separate F G f
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := Category.id_comp _

theorem ofObj_hom (x : (product F G).obj (.mk (op S))) {Y : Site} (q : Y ⟶ S)
    {i j : ι} (p : Y ⟶ U i) (r : Y ⟶ U j) (hp : p ≫ f i = q) (hr : r ≫ f j = q) :
    (((product F G).toDescentData f).obj x).hom q p r hp hr =
      ((F.toDescentData f).obj x.1).hom q p r hp hr ×ₘ
        ((G.toDescentData f).obj x.2).hom q p r hp hr := by
  dsimp only [toDescentData,DescentData.ofObj]
  rw [mapComp_inv,mapComp_hom]
  rfl

def toDescentDataIso :
    (F.toDescentData f).prod (G.toDescentData f) ⋙ combine F G f ≅
      (product F G).toDescentData f :=
  NatIso.ofComponents (fun x => DescentData.isoMk (fun _ => Iso.refl _) (by
    intro Y q i j p r hp hr
    simp only [Iso.refl_hom,CategoryTheory.Functor.map_id,Category.id_comp,Category.comp_id]
    exact ofObj_hom F G f x q p r hp hr)) (by
      intro x y φ
      apply DescentData.hom_ext
      intro i
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

end Diagram.ProductData

end LeanK6.Divisibility.Algebraic.Fibered
end
