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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.RelativeSpec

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


open Universal Windows Data.Moving

namespace Window

variable {m : ℕ} {T : Tree m} (hm : 2 ≤ m) (q : Slot T)

abbrev Ring := Coordinate hm (fits T) q

abbrev patch := relativeSpec (baseAt T) (Ring hm q)

def foot : patch hm q ⟶ baseAt T :=
  structureArrow _ _

theorem flat : AlgebraicGeometry.Flat (send (foot hm q)).left :=
  map_flat _ _ (Windows.flat hm (fits T) q)

theorem finite_presentation : AlgebraicGeometry.LocallyOfFinitePresentation (send (foot hm q)).left :=
  map_finite_presentation _ _ (Windows.finite_presentation hm (fits T) q)

abbrev Pair (X : Site) := Σ f : X ⟶ baseAt T, Plane hm ((fits T).push f.unop.hom.toRingHom) q

def values (X : Site) : (X ⟶ patch hm q) ≃ Pair hm q X :=
  (testEquiv (baseAt T) (Ring hm q)).trans
    (Equiv.sigmaCongrRight fun f => algebraicChart hm q (fits T) f)

theorem values_base (g : X ⟶ patch hm q) : (values hm q X g).1 = g ≫ foot hm q := rfl

theorem values_natural (g : X ⟶ patch hm q) (f : Y ⟶ X) :
    (values hm q Y (f ≫ g)).2 =
      Windows.push hm _ f.unop.hom.toRingHom q (values hm q X g).2 :=
  algebraic_chart_natural hm q (fits T) (g ≫ foot hm q) f
    (convert (baseAt T) (Ring hm q) g)

def moving (x : Pair hm q X) : Data.Moving ((raw T).push x.1.unop.hom.toRingHom) :=
  ofPlane hm _ q x.2

def encode (x : Pair hm q X) : CrossRatios (m+1) X :=
  global (moving hm q x).augment

theorem erase (x : Pair hm q X) :
    Universal.forget (encode hm q x) = entry T x.1 := rfl

theorem injective : Function.Injective (encode (X:=X) hm q) := by
  rintro ⟨f,x⟩ ⟨g,y⟩ e
  have h : f = g := entry_injective T (congrArg Universal.forget e)
  subst g
  have l : (ofPlane hm _ q x).Same (ofPlane hm _ q y) :=
    (augment_iff.mp (global_iff.mp e)).2
  have t : x = y := by
    apply place_injective (X:=X) hm ((fits T).push f.unop.hom.toRingHom) q
    exact congrArg (embed (S:=X) _) (point_eq.mpr l)
  cases t
  rfl

def value (g : X ⟶ patch hm q) : CrossRatios (m+1) X :=
  encode hm q (values hm q X g)

theorem forget_value (g : X ⟶ patch hm q) :
    Universal.forget (value hm q g) = entry T (g ≫ foot hm q) := rfl

theorem value_injective : Function.Injective (value (X:=X) hm q) :=
  (injective hm q).comp (values hm q X).injective

theorem value_pull (g : X ⟶ patch hm q) (f : Y ⟶ X) :
    pull f (value hm q g) = value hm q (f ≫ g) := by
  rw [value,encode,pull_global,value,encode,global_iff]
  apply augment_base
  unfold moving
  rw [values_natural]
  exact plane_natural _ _ _ _ _

end Window

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
