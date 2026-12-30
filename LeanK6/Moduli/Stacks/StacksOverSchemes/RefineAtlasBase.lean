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

public import LeanK6.Moduli.Stacks.StackMaps.Refinement

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered.RefineAtlas
open CategoryTheory Topology Filter Orbifold
open scoped CategoryTheory.Prod Classical
set_option synthInstance.maxSize 7000

namespace Pull
variable {B : Orbifold.Atlas} {T : Type} [TopologicalSpace T] (f : C(T,B.Obj))

def Obj (_f : C(T,B.Obj)) := T

instance : TopologicalSpace (Obj f) := inferInstanceAs (TopologicalSpace T)

instance : Groupoid.{0} (Obj f) where
  Hom x y := f x ⟶ f y
  id x := 𝟙 (f x)
  comp g h := g ≫ h
  id_comp g := Category.id_comp g
  comp_id g := Category.comp_id g
  assoc g h i := Category.assoc g h i
  inv g := Groupoid.inv g
  inv_comp g := Groupoid.inv_comp g
  comp_inv g := Groupoid.comp_inv g

def frame (g : Orbifold.Arrow (Obj f)) : T × T × Orbifold.Arrow B.Obj :=
  (g.src,g.tgt,⟨f g.src,f g.tgt,g.hom⟩)

instance : TopologicalSpace (Orbifold.Arrow (Obj f)) :=
  TopologicalSpace.induced (frame f) inferInstance

def atlas : Orbifold.Atlas where
  Obj := Obj f
  source := continuous_fst.comp (continuous_induced_dom (f := frame f))
  target := (continuous_fst.comp continuous_snd).comp (continuous_induced_dom (f := frame f))
  unit := continuous_induced_rng.mpr
    (continuous_id.prodMk (continuous_id.prodMk (B.unit.comp f.continuous)))

def point : (atlas f).Obj ≃ₜ T := Homeomorph.refl _

def arrow {x y : T} (g : f x ⟶ f y) : (point f).symm x ⟶ (point f).symm y := g

def proj : Orbifold.Atlas.Map (atlas f) B where
  base := {
    obj x := f x
    map g := g
    map_id _ := rfl
    map_comp _ _ := rfl }
  objects := f.continuous
  arrows := (continuous_snd.comp continuous_snd).comp (continuous_induced_dom (f := frame f))

theorem proj_point (x : (atlas f).Obj) : (proj f).base.obj x = f (point f x) := rfl

theorem proj_arrow {x y : T} (g : f x ⟶ f y) :
    (proj f).base.map (arrow f g) = g := rfl

instance : (proj f).base.Full where
  map_surjective g := ⟨g,rfl⟩

instance : (proj f).base.Faithful where
  map_injective h := h

theorem induced_arrows : (proj f).InducedArrows :=
  fun _ s t h => continuous_induced_rng.mpr (s.prodMk (t.prodMk h))

theorem continuous_iff {W : Type} [TopologicalSpace W] (g : W → Orbifold.Arrow (atlas f).Obj) :
    Continuous g ↔ Continuous (fun w => (g w).src) ∧ Continuous (fun w => (g w).tgt) ∧
      Continuous (fun w => (proj f).onArrow (g w)) :=
  ⟨fun h => ⟨(atlas f).source.comp h,(atlas f).target.comp h,(proj f).arrows.comp h⟩,
   fun h => induced_arrows f g h.1 h.2.1 h.2.2⟩

end Pull

end LeanK6.Divisibility.Algebraic.Fibered.RefineAtlas
end

