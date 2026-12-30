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

public import LeanK6.Moduli.UniversalCurve.Components.ProjectionCartesian
public import Mathlib.AlgebraicGeometry.Sites.Fpqc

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


open Universal AlgebraicGeometry

variable {A B D : SchemeOver}

namespace LocalModels

abbrev topology : GrothendieckTopology SchemeOver :=
  Scheme.fpqcTopology.over (Spec (CommRingCat.of ℂ))

theorem represents (B : SchemeOver) : Presieve.IsSheaf topology (yoneda.obj B) :=
  GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _

variable {P : Sieve A}

theorem ext (h : P ∈ topology A) {f g : A ⟶ B}
    (e : ∀ {D : SchemeOver} (u : D ⟶ A), P u → u ≫ f = u ≫ g) : f = g := by
  apply (represents B _ h).isSeparatedFor.ext
  intro D u hu
  exact e u hu

theorem glue (h : P ∈ topology A) (a : ∀ {D : SchemeOver} (u : D ⟶ A), P u → (D ⟶ B))
    (e : ∀ {D E : SchemeOver} (u : D ⟶ A) (l : P u) (v : E ⟶ D),
      v ≫ a u l = a (v ≫ u) (P.downward_closed l v)) :
    ∃ f : A ⟶ B, ∀ {D : SchemeOver} (u : D ⟶ A) (l : P u), u ≫ f = a u l := by
  let k : Presieve.FamilyOfElements (yoneda.obj B) P.arrows := fun _ u l => a u l
  have c : k.Compatible := by
    intro D E F v w u t l r z
    change v ≫ a u l = w ≫ a t r
    rw [e,e]
    congr 1
  exact ⟨(represents B _ h).amalgamate k c,fun u l => (represents B _ h).valid_glue c u l⟩

end LocalModels

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
