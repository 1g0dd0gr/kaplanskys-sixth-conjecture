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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.SmoothCoordinates
public import LeanK6.Moduli.UniversalCurve.StableFamilies.Projected

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 110000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models

variable {X Y Z W : Site} {F : Siteᵒᵖ ⥤ Type 1}


open Universal Windows Data.Moving

namespace Window

variable {m : ℕ} {T U : Tree m} (hm : 2 ≤ m) (q : Slot T) (r : Slot U)

open AlgebraicGeometry

theorem smooth_one (X : Site) (R : Type) [CommRing R] [Algebra X.unop R]
    (h : Algebra.IsStandardSmoothOfRelativeDimension 1 X.unop R) :
    SmoothOfRelativeDimension 1 (send (structureArrow X R)).left := by
  change SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap X.unop R)))
  apply HasRingHomProperty.Spec_iff.mpr
  apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mpr h

variable (i : Option (Fin m))

theorem marked_foot (T : Tree m) :
    SmoothOfRelativeDimension 1 (send (foot hm (markSlot T i))).left :=
  smooth_one (baseAt T) (Ring hm (markSlot T i)) (Windows.marked_dimension hm (fits T) i)

theorem marked_smooth (T : Tree m) :
    SmoothOfRelativeDimension 1 ((onto hm (markSlot T i)).left ≫ (Models.projection hm).left) := by
  change SmoothOfRelativeDimension 1 (onto hm (markSlot T i) ≫ Models.projection hm).left
  rw [square]
  have := marked_foot hm i T
  have := base_open T
  exact smoothOfRelativeDimension_comp 1 0 (send (foot hm (markSlot T i))).left (baseChart T).left

theorem in_marked_chart (u : space X ⟶ M m) (d : Data m X.unop) (k : d.Fits T)
    (v : classify hm X u = global d) :
    ∃ a : X ⟶ patch hm (markSlot T i), send a ≫ onto hm (markSlot T i) =
      u ≫ Models.marking hm i := by
  obtain ⟨a,e⟩ := (image_iff (X:=X) hm (markSlot T i) (Data.Moving.marked d i)).mp
    (open_mark hm k i)
  refine ⟨a,?_⟩
  apply (classify (Models.next hm) X).injective
  rw [classify_onto,← e,← oneMore_sections hm,Models.marked,v]
  exact (represent_augment (S:=X) (Data.Moving.marked d i)).symm.trans
    (congrArg (fun z : AffineFiber (S:=X) d => oneMore m X z.val) (embed_marked d i))

theorem projection_chart (x : (M m).left) : ∃ T : Tree m,
    (Models.marking hm i).left x ∈ Set.range (onto hm (markSlot T i)).left := by
  obtain ⟨K,_,_,_,u,e⟩ := geometric_lift (A:=M m) x
  obtain ⟨d,k⟩ := trivialize (classify hm (spec K) u)
  obtain ⟨a,l⟩ := in_marked_chart hm i u d (Components.adapted d) k.symm
  refine ⟨_,(send a).left (IsLocalRing.closedPoint K),?_⟩
  rw [← e]
  exact congrArg (fun b : space (spec K) ⟶ C m => b.left (IsLocalRing.closedPoint K)) l

end Window

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
