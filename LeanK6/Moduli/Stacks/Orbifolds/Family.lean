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

public import LeanK6.Moduli.Stacks.Orbifolds.Descent

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps

namespace LeanK6.Divisibility.Orbifold

universe u v w z

open scoped CategoryTheory.Prod

namespace Atlas

structure Family (A D B : Atlas) where
  base : A.Obj × D.Obj ⥤ B.Obj
  objects : Continuous base.obj
  arrows : Continuous (fun p : Arrow A.Obj × Arrow D.Obj =>
    (⟨base.obj (p.1.src,p.2.src),base.obj (p.1.tgt,p.2.tgt),
      base.map (p.1.hom ×ₘ p.2.hom)⟩ : Arrow B.Obj))

namespace Family

variable {A D B : Atlas} (F : Family A D B)

def left (d : D.Obj) : Map A B where
  base := CategoryTheory.Prod.sectL A.Obj d ⋙ F.base
  objects := F.objects.comp (continuous_id.prodMk continuous_const)
  arrows := F.arrows.comp (continuous_id.prodMk (continuous_const (y := (⟨d,d,𝟙 d⟩ : Arrow D.Obj))))

def right (x : A.Obj) : Map D B where
  base := CategoryTheory.Prod.sectR x D.Obj ⋙ F.base
  objects := F.objects.comp (continuous_const.prodMk continuous_id)
  arrows := F.arrows.comp ((continuous_const (y := (⟨x,x,𝟙 x⟩ : Arrow A.Obj))).prodMk continuous_id)

def sweep {d d' : D.Obj} (g : d ⟶ d') : C(A.Obj,Arrow B.Obj) :=
  ⟨fun x => ⟨F.base.obj (x,d), F.base.obj (x,d'), F.base.map (𝟙 x ×ₘ g)⟩,
    F.arrows.comp (A.unit.prodMk (continuous_const (y := (⟨d,d',g⟩ : Arrow D.Obj))))⟩

def sweep' {x y : A.Obj} (g : x ⟶ y) : C(D.Obj,Arrow B.Obj) :=
  ⟨fun d => ⟨F.base.obj (x,d), F.base.obj (y,d), F.base.map (g ×ₘ 𝟙 d)⟩,
    F.arrows.comp ((continuous_const (y := (⟨x,y,g⟩ : Arrow A.Obj))).prodMk D.unit)⟩

variable {x y : A.Obj} {d d' : D.Obj}

theorem segment_segment (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient d d') :
    (F.left d).induced.map (A.segment p) ≫ (F.right y).induced.map (D.segment q) =
      (F.right x).induced.map (D.segment q) ≫ (F.left d').induced.map (A.segment p) := by
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  obtain ⟨q,rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  rw [Map.map_segment,Map.map_segment,Map.map_segment,Map.map_segment,
    ← B.segment_trans,← B.segment_trans]
  apply congrArg B.segment
  exact _root_.Quotient.sound (Path.Homotopic.map_trans_evalAt
    (Space.traverse ⟨F.base.obj,F.objects⟩ q) p)

theorem segment_jump (p : Path.Homotopic.Quotient x y) (g : d ⟶ d') :
    (F.left d).induced.map (A.segment p) ≫ (F.right y).induced.map (D.jump g) =
      (F.right x).induced.map (D.jump g) ≫ (F.left d').induced.map (A.segment p) := by
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  rw [Map.map_segment,Map.map_jump,Map.map_jump,Map.map_segment]
  exact B.square (p.map (F.sweep g).continuous)

theorem jump_segment (g : x ⟶ y) (q : Path.Homotopic.Quotient d d') :
    (F.left d).induced.map (A.jump g) ≫ (F.right y).induced.map (D.segment q) =
      (F.right x).induced.map (D.segment q) ≫ (F.left d').induced.map (A.jump g) := by
  obtain ⟨q,rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  rw [Map.map_jump,Map.map_segment,Map.map_segment,Map.map_jump]
  exact (B.square (q.map (F.sweep' g).continuous)).symm

theorem jump_jump (g : x ⟶ y) (h : d ⟶ d') :
    (F.left d).induced.map (A.jump g) ≫ (F.right y).induced.map (D.jump h) =
      (F.right x).induced.map (D.jump h) ≫ (F.left d').induced.map (A.jump g) := by
  rw [Map.map_jump,Map.map_jump,Map.map_jump,Map.map_jump,← B.jump_comp,← B.jump_comp]
  change B.jump (F.base.map (g ×ₘ 𝟙 d) ≫ F.base.map (𝟙 y ×ₘ h)) =
    B.jump (F.base.map (𝟙 x ×ₘ h) ≫ F.base.map (g ×ₘ 𝟙 d'))
  rw [← F.base.map_comp,← F.base.map_comp]
  congr 2
  exact Prod.ext ((Category.comp_id g).trans (Category.id_comp g).symm)
    ((Category.id_comp h).trans (Category.comp_id h).symm)

def horizontal (d : D.Orb) : A.Orb ⥤ B.Orb := (F.left (D.point d)).induced

def vertical (x : A.Orb) : D.Orb ⥤ B.Orb := (F.right (A.point x)).induced

theorem interchange {x y : A.Orb} {d d' : D.Orb} (p : x ⟶ y) (q : d ⟶ d') :
    (F.horizontal d).map p ≫ (F.vertical y).map q =
      (F.vertical x).map q ≫ (F.horizontal d').map p := by
  refine D.induction (fun {d d'} q => (F.horizontal d).map p ≫ (F.vertical y).map q =
    (F.vertical x).map q ≫ (F.horizontal d').map p) ?_ ?_ ?_ q
  · intro d d' q
    exact naturality (F := F.horizontal (D.vertex d)) (G := F.horizontal (D.vertex d'))
      (fun z => (F.vertical z).map (D.segment q))
      (fun p => F.segment_segment p q) (fun g => F.jump_segment g q) p
  · intro d d' g
    exact naturality (F := F.horizontal (D.vertex d)) (G := F.horizontal (D.vertex d'))
      (fun z => (F.vertical z).map (D.jump g))
      (fun p => F.segment_jump p g) (fun h => F.jump_jump h g) p
  · intro d e f q r hq hr
    rw [(F.vertical y).map_comp,(F.vertical x).map_comp,← Category.assoc,hq,
      Category.assoc,hr,Category.assoc]

def tracks {d d' : D.Orb} (q : d ⟶ d') : F.horizontal d ⟶ F.horizontal d' where
  app x := (F.vertical x).map q
  naturality {_ _} p := F.interchange p q

def induced : A.Orb × D.Orb ⥤ B.Orb where
  obj x := (F.horizontal x.2).obj x.1
  map {x y} p := (F.horizontal x.2).map p.1 ≫ (F.vertical y.1).map p.2
  map_id x := by
    change (F.horizontal x.2).map (𝟙 x.1) ≫ (F.vertical x.1).map (𝟙 x.2) = _
    rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id,Category.id_comp]
    rfl
  map_comp {x y z} p q := by
    change (F.horizontal x.2).map (p.1 ≫ q.1) ≫ (F.vertical z.1).map (p.2 ≫ q.2) = _
    rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp,Category.assoc,
      ← Category.assoc ((F.horizontal x.2).map q.1),F.interchange,Category.assoc]
    simp only [Category.assoc]

theorem lemma_4_1 (E : LocalSystem B.Orb) (ss : E.Semisimple) (c : E.H)
    {a : Representatives A.Orb} {b : Representatives B.Orb}
    {d d' : D.Orb} (γ : d ⟶ d')
    (hf : a.Admissible b (F.horizontal d)) (hg : a.Admissible b (F.horizontal d'))
    {x y : A.Orb} (p : x ⟶ y) :
    (b.lift E ss c).val _ _ ((F.horizontal d').map p) =
      E.parallel ((F.vertical x).map γ) ((b.lift E ss c).val _ _ ((F.horizontal d).map p)) :=
  Representatives.along hf hg E ss c (F.tracks γ) p

end Family

end Atlas

end LeanK6.Divisibility.Orbifold
end
