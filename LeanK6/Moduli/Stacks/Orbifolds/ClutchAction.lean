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

public import LeanK6.Moduli.Stacks.Orbifolds.ActionMap
public import LeanK6.Moduli.Stacks.Orbifolds.Family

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

open Harmonic
open scoped CategoryTheory.Prod

namespace Action

variable {A D B : Cover} (f : Cover.Map (A.prod D) B)

def chartFamily : Chart A × Chart D ⥤ Chart B where
  obj x := ⟨f.map (x.1.val,x.2.val)⟩
  map {_ y} g := ⟨f.hom (g.1.val,g.2.val),
    (f.equiv (g.1.val,g.2.val) (y.1.val,y.2.val)).symm.trans
      (congrArg f.map (Prod.ext g.1.property g.2.property))⟩
  map_id _ := Subtype.ext (map_one f.hom)
  map_comp g h := Subtype.ext (map_mul f.hom (g.1.val,g.2.val) (h.1.val,h.2.val))

variable [TopologicalSpace A.space] [TopologicalSpace D.space] [TopologicalSpace B.space]
    (hf : Continuous (fun p : A.space × D.space => f.map p))

include hf in
theorem family_continuous : Continuous (chartFamily f).obj :=
  (chartHomeo B).symm.continuous.comp (hf.comp
    (((chartHomeo A).continuous.comp continuous_fst).prodMk
      ((chartHomeo D).continuous.comp continuous_snd)))

def continuousFamily : Atlas.Family (atlas A) (atlas D) (atlas B) where
  base := chartFamily f
  objects := family_continuous f hf
  arrows := by
    obtain ⟨s,t,c⟩ := (continuous_arrows A id).mp continuous_id
    obtain ⟨s',t',c'⟩ := (continuous_arrows D id).mp continuous_id
    refine (continuous_arrows B _).mpr ⟨(family_continuous f hf).comp
      ((s.comp continuous_fst).prodMk (s'.comp continuous_snd)),
      (family_continuous f hf).comp ((t.comp continuous_fst).prodMk (t'.comp continuous_snd)),?_⟩
    exact ((c.comp_continuous continuous_fst).prodMk
      (c'.comp_continuous continuous_snd)).comp f.hom

theorem label_horizontal (d : (atlas D).Orb) {x y : (atlas A).Orb} (p : x ⟶ y) :
    Point.label ((labels B).map (((continuousFamily f hf).horizontal d).map p)) =
      f.hom (Point.label ((labels A).map p),1) :=
  label_map (f.comp (A.left D ((atlas D).point d).val))
    ((continuousFamily f hf).left ((atlas D).point d)).objects p

theorem label_vertical (x : (atlas A).Orb) {d e : (atlas D).Orb} (q : d ⟶ e) :
    Point.label ((labels B).map (((continuousFamily f hf).vertical x).map q)) =
      f.hom (1,Point.label ((labels D).map q)) :=
  label_map (f.comp (A.right D ((atlas A).point x).val))
    ((continuousFamily f hf).right ((atlas A).point x)).objects q

theorem label_family {x y : (atlas A).Orb} {d e : (atlas D).Orb} (p : x ⟶ y) (q : d ⟶ e) :
    Point.label ((labels B).map ((continuousFamily f hf).induced.map (p ×ₘ q))) =
      f.hom (Point.label ((labels A).map p),Point.label ((labels D).map q)) := by
  change Point.label ((labels B).map (((continuousFamily f hf).horizontal d).map p ≫
    ((continuousFamily f hf).vertical y).map q)) = _
  rw [label_comp,label_horizontal,label_vertical,← map_mul]
  exact congrArg f.hom (Prod.ext (mul_one _) (one_mul _))

end Action

namespace Atlas.Family

variable {A D B : Atlas} (F : Family A D B)

theorem map_jumps {x y : A.Obj} {d e : D.Obj} (g : x ⟶ y) (h : d ⟶ e) :
    F.induced.map (A.jump g ×ₘ D.jump h) = B.jump (F.base.map (g ×ₘ h)) := by
  change (F.left d).induced.map (A.jump g) ≫ (F.right y).induced.map (D.jump h) = _
  rw [Map.map_jump,Map.map_jump,← B.jump_comp]
  change B.jump (F.base.map (g ×ₘ 𝟙 d) ≫ F.base.map (𝟙 y ×ₘ h)) = _
  rw [← F.base.map_comp]
  exact congrArg (fun u : (x,d) ⟶ (y,e) => B.jump (F.base.map u))
    (Prod.ext (Category.comp_id g) (Category.id_comp h))

theorem map_horizontal {x y : A.Orb} (p : x ⟶ y) (d : D.Orb) :
    F.induced.map (p ×ₘ 𝟙 d) = (F.horizontal d).map p := by
  change (F.horizontal d).map p ≫ (F.vertical y).map (𝟙 d) = _
  rw [CategoryTheory.Functor.map_id]
  exact Category.comp_id ((F.horizontal d).map p)

theorem map_vertical (x : A.Orb) {d e : D.Orb} (q : d ⟶ e) :
    F.induced.map (𝟙 x ×ₘ q) = (F.vertical x).map q := by
  change (F.horizontal d).map (𝟙 x) ≫ (F.vertical x).map q = _
  rw [CategoryTheory.Functor.map_id,Category.id_comp]

end Atlas.Family

end LeanK6.Divisibility.Orbifold
end
