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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.AlignedCurve
public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionNormalize
public import LeanK6.Moduli.UniversalCurve.StableFamilies.StablePresentation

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

open ProjectiveLine Components
variable {m : ℕ} {K : Type} [Field K] [Algebra ℂ K] {hm : 2 ≤ m}
variable {p : A ⟶ space (spec K)} {s : Option (Fin m) → (space (spec K) ⟶ A)}
variable (G : RationalTree hm p s)

namespace RationalTree

open Geometry

variable [IsAlgClosed K]
include G

theorem classify_tree (h : Function.Injective s) :
    ∃ (d : Data m K) (e : A ≅ Geometry.curve hm d),
      e.hom ≫ Geometry.π hm d = p ∧ ∀ i, s i ≫ e.hom = FamilyOf.mark (X:=spec K) hm d i := by
  obtain ⟨d,⟨a⟩⟩ := G.normalized_alignment h
  exact ⟨d,a.iso,a.over,a.label G.normalized_output⟩

theorem model (h : Function.Injective s) :
    ∃ (x : space (spec K) ⟶ M m) (f : A ⟶ C m),
      IsPullback p f x (Models.projection hm) ∧ ∀ i, s i ≫ f = x ≫ Models.marking hm i := by
  obtain ⟨d,e,b,c⟩ := G.classify_tree h
  refine ⟨FamilyOf.base (X:=spec K) hm d,e.hom ≫ FamilyOf.total (X:=spec K) hm d,?_,?_⟩
  · refine IsPullback.of_iso_pullback ⟨?_⟩ e b rfl
    rw [← b,Category.assoc,Category.assoc]
    exact congrArg (e.hom ≫ ·) (Pull.square hm (FamilyOf.base (X:=spec K) hm d))
  · intro i
    rw [← Category.assoc,c]
    exact Pull.mark_total _ _ _

end RationalTree

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
