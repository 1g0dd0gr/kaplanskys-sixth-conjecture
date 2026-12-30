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

public import LeanK6.Moduli.NormalizedBoundary.Morphism
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 64000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open RootAlgebra RootAlgebra.Normalization Moduli
open scoped Classical
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]
variable {S T U V : Site}

abbrev Above (W : Ambient m r S) := CostructuredArrow (over m r S) W

namespace Above
variable {W : Ambient m r S}

def point (X : Above W) : Fiber W := Fiber.change X.hom X.left.point

def strict (p : Fiber W) : Above W :=
  CostructuredArrow.mk
    (show (over m r S).obj ⟨W,p.val,p.property⟩ ⟶ W from 𝟙 W)

theorem point_strict (p : Fiber W) : point (strict p) = p := rfl

theorem ext {X Y : Above W} (f g : X ⟶ Y) : f = g := by
  apply CostructuredArrow.hom_ext
  apply Object.Hom.ext
  apply (cancel_mono Y.hom).mp
  exact (CostructuredArrow.w f).trans (CostructuredArrow.w g).symm

def lift {X Y : Above W} (h : point X = point Y) : X ⟶ Y := by
  let u : X.left ⟶ Y.left := ⟨X.hom ≫ inv Y.hom,congrArg Subtype.val h⟩
  refine CostructuredArrow.homMk u ?_
  change (X.hom ≫ inv Y.hom) ≫ Y.hom = X.hom
  rw [Category.assoc,IsIso.inv_hom_id,Category.comp_id]

def project (W : Ambient m r S) : Above W ⥤ Discrete (Fiber W) where
  obj X := .mk (point X)
  map u := eqToHom (congrArg Discrete.mk (Subtype.ext u.left.agree))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

def fullyFaithful (W : Ambient m r S) : (project W).FullyFaithful where
  preimage u := lift (Discrete.eq_of_hom u)
  map_preimage _ := Subsingleton.elim _ _
  preimage_map _ := ext _ _

instance equivalence (W : Ambient m r S) : (project W).IsEquivalence where
  faithful := (fullyFaithful W).faithful
  full := (fullyFaithful W).full
  essSurj := ⟨fun p => ⟨strict p.as,⟨Iso.refl p⟩⟩⟩

def discrete (W : Ambient m r S) : Above W ≌ Discrete (Fiber W) :=
  (project W).asEquivalence

end Above

end LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
end
