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

public import LeanK6.Moduli.Stacks.StackMaps.TwoMorphism
public import LeanK6.Moduli.Stacks.StackMaps.Transformation
public import LeanK6.Moduli.Stacks.StackMaps.LocalMap

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic
open Set Filter Topology
open scoped ContDiff
open CategoryTheory
open scoped CategoryTheory.Prod

variable {A D Z : Presentation} {f g : Morphism A D Z}

theorem Affine.continuous_glue {X Y B : Affine} {p : Regular X B} {q : Regular Y B}
    {T : Type} [TopologicalSpace T] {u : T → X.C} {v : T → Y.C}
    (hu : Continuous u) (hv : Continuous v) (h : ∀ t, p.map (u t) = q.map (v t)) :
    Continuous fun t => glue (u t) (v t) (h t) := by
  refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
  cases j with
  | inl i => exact (continuous_apply i).comp hu.subtypeVal
  | inr i => exact (continuous_apply i).comp hv.subtypeVal

theorem Morphism.section_centre (f : Morphism A D Z) (i : A.Obj × D.Obj) :
    f.sectionAt i ⟨i,f.mem i⟩ = f.lift i := by
  change (f.branch i).e.symm (base A D i) = f.lift i
  rw [← f.lift_eq i]
  exact (f.branch i).centre

namespace TwoMorphism

variable (η : TwoMorphism f g) {i j l m x y : A.Obj × D.Obj}

def arrow (h : x ∈ f.U i) (k : x ∈ g.U j) : f.obj i ⟨x,h⟩ ⟶ g.obj j ⟨x,k⟩ :=
  let e := (f.section_eq h).trans (g.section_eq k).symm
  Z.arrow (η.app _ _ e) (η.source ℂ _ _ e) (η.target ℂ _ _ e)

theorem naturality (h : x ∈ f.U i) (k : y ∈ f.U j) (r : x ∈ g.U l) (s : y ∈ g.U m)
    (a : x ⟶ y) :
    f.arrow h k a ≫ η.arrow k s = η.arrow h r ≫ g.arrow r s a := by
  apply Subtype.ext
  exact η.natural ℂ (f.sectionAt i ⟨x,h⟩) (f.sectionAt j ⟨y,k⟩)
    (g.sectionAt l ⟨x,r⟩) (g.sectionAt m ⟨y,s⟩) (A.raw a.1) (D.raw a.2)
    (f.start h a) (f.stop k a) (g.start r a) (g.stop s a)

theorem continuous (i j : A.Obj × D.Obj) :
    Continuous (fun t : ↥(f.U i ∩ g.U j) =>
      (⟨_,_,η.arrow t.property.1 t.property.2⟩ : Orbifold.Arrow Z.Obj)) := by
  have hf : Continuous (fun t : ↥(f.U i ∩ g.U j) => (⟨t.val,t.property.1⟩ : f.U i)) :=
    continuous_subtypeVal.subtype_mk _
  have hg : Continuous (fun t : ↥(f.U i ∩ g.U j) => (⟨t.val,t.property.2⟩ : g.U j)) :=
    continuous_subtypeVal.subtype_mk _
  apply (Z.continuous_arrows _).mpr
  exact η.r.continuous.comp (Affine.continuous_glue
    ((f.sectionAt i).continuous.comp hf) ((g.sectionAt j).continuous.comp hg)
    (fun t => (f.section_eq t.property.1).trans (g.section_eq t.property.2).symm))

def transformation : ChartMaps.LocalMap.Transformation f.localMap g.localMap where
  app := η.arrow
  natural := η.naturality
  continuous := η.continuous

theorem raw_component (x : A.Obj × D.Obj) :
    Z.raw (η.arrow (f.mem x) (g.mem x)) =
      η.app (f.lift x) (g.lift x) ((f.lift_eq x).trans (g.lift_eq x).symm) := by
  change η.r.map (Affine.glue _ _ ((f.section_eq (f.mem x)).trans (g.section_eq (g.mem x)).symm)) =
    η.r.map (Affine.glue _ _ ((f.lift_eq x).trans (g.lift_eq x).symm))
  apply congrArg η.r.map
  apply Subtype.ext
  change (Affine.pair (f.sectionAt x ⟨x,f.mem x⟩) (g.sectionAt x ⟨x,g.mem x⟩)).val =
    (Affine.pair (f.lift x) (g.lift x)).val
  rw [f.section_centre,g.section_centre]

variable [LocallyPathConnectedSpace A.atlas.Obj] [LocallyPathConnectedSpace D.atlas.Obj]

def induced : f.localMap.induced ⟶ g.localMap.induced := η.transformation.induced

theorem induced_app (x : A.Obj × D.Obj) :
    η.induced.app ((ChartMaps.product A.atlas D.atlas).vertex x) =
      Z.atlas.jump (η.arrow (f.mem x) (g.mem x)) := rfl

theorem induced_inside (h : x ∈ f.U i) (k : x ∈ g.U j) :
    f.localMap.change (f.mem x) h (𝟙 x) ≫ Z.atlas.jump (η.arrow h k) =
      η.induced.app ((ChartMaps.product A.atlas D.atlas).vertex x) ≫
        g.localMap.change (g.mem x) k (𝟙 x) :=
  η.transformation.change (f.mem x) h (g.mem x) k (𝟙 x)

def inducedIso : f.localMap.induced ≅ g.localMap.induced :=
  NatIso.ofComponents (fun x => asIso (η.induced.app x)) (fun _ => η.induced.naturality _)

theorem inducedIso_hom : η.inducedIso.hom = η.induced := rfl

end TwoMorphism

end LeanK6.Divisibility.Algebraic
end
