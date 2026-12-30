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
public import LeanK6.Divisibility.ProductCategories.RepMonoidalCopFlip
public import Mathlib.Algebra.Module.TransferInstance

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.ProductCenter
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open LeanK6.Ultra
open LeanK6.GroundField Module LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.IntegralTensors.RegularMeridian
open LeanK6.Statements.Fusion LeanK6.TraceBounds.External General
open scoped TensorProduct Kronecker

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Copposite
open MonoidalOpposite

variable {K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H]
  [Fintype ι] [DecidableEq ι] {t : Table ι}
  (b : Basis ι K H) (hb : Fits b t)
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))

local notation "𝒞" => RepCat K H
local notation "J" => hopf b hb hs
local notation "𝓓" => Reps b hb hs
local notation "F" => forward b hb hs
local notation "Q" => equiv b hb hs

section
variable {C : Type 1} [Category.{0} C]

def forgetEquiv (X Y : Cᴹᵒᵖ) : (X ⟶ Y) ≃ (X.unmop ⟶ Y.unmop) where
  toFun f := f.unmop
  invFun f := f.mop
  left_inv _ := rfl
  right_inv _ := rfl

variable [Preadditive C]

scoped instance preadditive : Preadditive Cᴹᵒᵖ where
  homGroup X Y := (forgetEquiv X Y).addCommGroup
  add_comp X Y Z f g h :=
    (forgetEquiv X Z).injective (Preadditive.add_comp X.unmop Y.unmop Z.unmop f.unmop g.unmop h.unmop)
  comp_add X Y Z f g h :=
    (forgetEquiv X Z).injective (Preadditive.comp_add X.unmop Y.unmop Z.unmop f.unmop g.unmop h.unmop)

def forgetAddEquiv (X Y : Cᴹᵒᵖ) : (X ⟶ Y) ≃+ (X.unmop ⟶ Y.unmop) where
  toEquiv := forgetEquiv X Y
  map_add' _ _ := rfl

scoped instance linear [Linear K C] : Linear K Cᴹᵒᵖ where
  homModule X Y := (forgetAddEquiv X Y).module K
  smul_comp X Y Z r f g :=
    (forgetEquiv X Z).injective (Linear.smul_comp X.unmop Y.unmop Z.unmop r f.unmop g.unmop)
  comp_smul X Y Z f r g :=
    (forgetEquiv X Z).injective (Linear.comp_smul X.unmop Y.unmop Z.unmop f.unmop r g.unmop)

end

instance : (Q).functor.Additive where
  map_add := rfl

instance : (Q).functor.Linear K where
  map_smul _ _ := rfl

instance : (Q).inverse.Linear K where
  map_smul _ _ := rfl

end Copposite

end LeanK6.Divisibility.ProductCenter
end
