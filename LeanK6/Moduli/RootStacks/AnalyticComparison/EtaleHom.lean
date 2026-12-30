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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.EtaleRestrictions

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

namespace Atlas
open Pseudofunctor

abbrev members (R : Sieve S) (i : R.arrows.category) := i.obj.hom

variable {A : Atlas} [A.Prestack] {R : Sieve S} {X Y : Section A S}
    (p : canonical (members R) X ⟶ canonical (members R) Y)

def stage (f : T ⟶ S) (hf : R f) : X.restrict f ⟶ Y.restrict f :=
  p.hom (R.arrows.categoryMk f hf)

theorem stage_pull (f : T ⟶ S) (hf : R f) (g : U ⟶ T) :
    (stage p f hf).restrict g = stage p (g ≫ f) (R.downward_closed hf g) := by
  let i := R.arrows.categoryMk f hf
  let j := R.arrows.categoryMk (g ≫ f) (R.downward_closed hf g)
  have c := p.comm (g ≫ f) (i₁:=i) (i₂:=j) g (𝟙 U) rfl rfl
  change (stage p f hf).restrict g ≫
      Descent.trans (canonical (members R) Y) (g ≫ f) (i:=i) (j:=j) g (𝟙 U) rfl rfl =
    Descent.trans (canonical (members R) X) (g ≫ f) (i:=i) (j:=j) g (𝟙 U) rfl rfl ≫
      stage p (g ≫ f) (R.downward_closed hf g) at c
  rw [canonical_trans,canonical_trans] at c
  change (stage p f hf).restrict g ≫ 𝟙 _ = 𝟙 _ ≫ stage p (g ≫ f) (R.downward_closed hf g) at c
  rwa [Category.comp_id,Category.id_comp] at c

def partialMap : Section.Partial X Y R where
  app f x y hf := (stage p f hf).app (𝟙 _) x y
  natural f x y hf g := by
    rw [← stage_pull p f hf g]
    exact (stage p f hf).natural (𝟙 _) x y g

def fullyFaithful (A : Atlas) [A.Prestack] (h : R ∈ etaleTopology S) :
    (A.diagram.toDescentData (members R)).FullyFaithful where
  preimage p := (partialMap p).global h
  preimage_map p := by
    apply Section.Hom.ext_cover h
    intro T f x y hf
    exact (Section.Partial.global_app _ f x y h hf)
  map_preimage p := by
    apply DescentData.hom_ext
    intro i
    apply Section.Hom.ext
    intro T f x y
    refine ((partialMap p).global_app (f ≫ i.obj.hom) x y h
      (R.downward_closed i.property f)).trans ?_
    change (stage p (f ≫ i.obj.hom) _).app (𝟙 T) x y = _
    rw [← stage_pull p i.obj.hom i.property f]
    rfl

end Atlas

end LeanK6.Divisibility.RootComparison.Etale
end
