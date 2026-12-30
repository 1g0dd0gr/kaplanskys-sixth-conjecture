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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.RelativeChart

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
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

theorem cartesian_of_affine {P : SchemeOver}
    {l : P ⟶ A} {r : P ⟶ B} {a : A ⟶ D} {b : B ⟶ D}
    (e : l ≫ a = r ≫ b)
    (h : ∀ {Y : Site} (u : space Y ⟶ A) (v : space Y ⟶ B), u ≫ a = v ≫ b →
      ∃! w : space Y ⟶ P, w ≫ l = u ∧ w ≫ r = v) :
    IsPullback l r a b := by
  let t := pullback.lift l r e
  have F : t ≫ pullback.fst a b = l := pullback.lift_fst l r e
  have G : t ≫ pullback.snd a b = r := pullback.lift_snd l r e
  have : IsIso t := by
    apply iso_of_affine
    intro Y
    have w (x : space Y ⟶ pullback a b) :=
      h (x ≫ pullback.fst a b) (x ≫ pullback.snd a b)
        (by rw [Category.assoc,Category.assoc,pullback.condition])
    constructor
    · intro u v q
      dsimp only at q
      exact (w (u ≫ t)).unique
        ⟨by rw [Category.assoc,F],by rw [Category.assoc,G]⟩
        ⟨by rw [q,Category.assoc,F],by rw [q,Category.assoc,G]⟩
    · intro x
      obtain ⟨u,⟨p,q⟩,_⟩ := w x
      refine ⟨u,pullback.hom_ext ?_ ?_⟩
      · dsimp only
        rw [Category.assoc,F,p]
      · dsimp only
        rw [Category.assoc,G,q]
  exact IsPullback.of_iso_pullback ⟨e⟩ (asIso t) F G

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
