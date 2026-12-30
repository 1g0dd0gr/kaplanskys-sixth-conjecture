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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.PresentedFiber
public import LeanK6.Moduli.UniversalCurve.Deformations.CompareFiber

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

namespace Comparison

variable {m : ℕ} {p : A ⟶ B} (R : Comparison m p) (hm : 2 ≤ m)

open Change LeanK6.Divisibility.RootRatios.CompareFiber

def Recognized : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra ℂ K] (t : space (spec K) ⟶ B),
    ∃ (d : Data m K), R.base t = global (S:=spec K) d ∧
      ∃ D : PresentedFiber p t d, D.Reads R

theorem over_left :
    (R.morphism hm).left ≫ (Pull.π hm (R.classifier hm)).left = p.left :=
  congrArg (fun g : A ⟶ B => g.left) (R.over hm)

theorem test (X : Site) (t : space X ⟶ B) (d : Data m X.unop) (e : R.base t = global d)
    (h : IsIso (R.onChange hm t d e).left) :
    LeanK6.Divisibility.RootRatios.CompareFiber.Test (Pull.π hm (R.classifier hm)).left (R.morphism hm).left t.left :=
  (square_iff _ _ _ (R.over_left hm) t.left (Change.cartesian p t)
    (FamilyOf.transfer_cartesian hm d _ t (R.reads hm t d e))
    (R.onChange hm t d e).left
    (congrArg (fun g : Change.source p t ⟶ Pull.curve hm (R.classifier hm) => g.left)
      (R.onChange_original hm t d e))
    (congrArg (fun g : Change.source p t ⟶ space X => g.left)
      (R.onChange_base hm t d e))).mp h

variable [Flat p.left] [LocallyOfFinitePresentation p.left] [IsProper p.left]

theorem isIso_left (h : R.Recognized) : IsIso (R.morphism hm).left := by
  have := Pull.proper hm (R.classifier hm)
  have := Pull.locally_finitely_presented hm (R.classifier hm)
  apply isIso_of_geometric _ _ _ (R.over_left hm)
  intro K _ _ a
  let := (show ℂ →+* K from (Spec.preimage (a ≫ B.hom)).hom).toAlgebra
  let t : space (spec K) ⟶ B := overSite a
  obtain ⟨d,e,D,k⟩ := h K t
  apply (baseChange_iff ..).mpr
  exact R.test hm (spec K) t d e (D.isIso R hm e k)

theorem isIso (h : R.Recognized) : IsIso (R.morphism hm) := by
  have : IsIso ((Over.forget _).map (R.morphism hm)) := R.isIso_left hm h
  exact isIso_of_reflects_iso (R.morphism hm) (Over.forget _)

def iso (h : R.Recognized) : A ≅ Pull.curve hm (R.classifier hm) :=
  let := R.isIso hm h
  asIso (R.morphism hm)

theorem iso_base (h : R.Recognized) :
    (R.iso hm h).hom ≫ Pull.π hm (R.classifier hm) = p := R.over hm

theorem iso_marked (h : R.Recognized) {s : Option (Fin m) → (B ⟶ A)}
    (b : ∀ i, s i ≫ p = 𝟙 B) (u : R.Marked s) (i : Option (Fin m)) :
    s i ≫ (R.iso hm h).hom = Pull.mark hm (R.classifier hm) i :=
  R.marks hm s b u i

end Comparison

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
