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
public import LeanK6.TensorNorms.FusionCategories.Realize
public import LeanK6.TensorNorms.FusionNorms.Braided

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5500

namespace LeanK6.Divisibility.General
open CategoryTheory MonoidalCategory Matrix Module
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.IntegralTensors.RegularMeridian LeanK6.Statements.Fusion
open scoped Kronecker

variable {K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
  {t : Table ι} (b : Basis ι K H) (hb : Fits b t)
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))

variable (Z W : Center (RepCat K H))

def subspace : Submodule K (Z.1 ⟶ W.1) where
  carrier := {f | ∀ U : RepCat K H,
    halfMat W.2 U * (RepCat.mat f ⊗ₖ (1 : Matrix U.V U.V K)) =
    ((1 : Matrix U.V U.V K) ⊗ₖ RepCat.mat f) * halfMat Z.2 U}
  zero_mem' := by
    intro U
    rw [RepCat.mat_zero,Matrix.zero_kronecker,Matrix.kronecker_zero,Matrix.zero_mul,Matrix.mul_zero]
  add_mem' := by
    intro f g hf hg U
    rw [RepCat.mat_add,Matrix.add_kronecker,Matrix.kronecker_add,
      Matrix.mul_add,Matrix.add_mul,hf U,hg U]
  smul_mem' := by
    intro c f h U
    rw [RepCat.mat_smul,Matrix.smul_kronecker,Matrix.kronecker_smul,
      Matrix.mul_smul,Matrix.smul_mul,h U]

def toSubspace : (Z ⟶ W) ≃ subspace Z W where
  toFun f := ⟨f.f,fun U => congrArg RepCat.mat (f.comm U)⟩
  invFun f := ⟨f.val,fun U => RepCat.hom_ext (f.property U)⟩
  left_inv _ := rfl
  right_inv _ := rfl

scoped instance preadditive : Preadditive (Center (RepCat K H)) where
  homGroup X Y := (toSubspace X Y).addCommGroup
  add_comp _ _ _ f g h := Center.ext _ _ (Preadditive.add_comp _ _ _ f.f g.f h.f)
  comp_add _ _ _ f g h := Center.ext _ _ (Preadditive.comp_add _ _ _ f.f g.f h.f)

scoped instance linear : Linear K (Center (RepCat K H)) where
  homModule X Y := (toSubspace X Y).addEquiv.module K
  smul_comp _ _ _ r f g := Center.ext _ _ (Linear.smul_comp _ _ _ r f.f g.f)
  comp_smul _ _ _ f r g := Center.ext _ _ (Linear.comp_smul _ _ _ f.f r g.f)

scoped instance additiveForget : (Center.forget (RepCat K H)).Additive where
  map_add := rfl

scoped instance linearForget : (Center.forget (RepCat K H)).Linear K where
  map_smul _ _ := rfl

abbrev F (K H : Type) [Field K] [Ring H] [HopfAlgebra K H] :=
  𝟭 (Center (RepCat K H))

variable {Z W} {b hb}

def hom (f : Matrix W.1.V Z.1.V K)
    (hf : f ∈ Maps (letterOf b hb Z) (letterOf b hb W)) : Z ⟶ W where
  f := RepCat.ofMat f ((mem_arrows b hb Z.1.ρ W.1.ρ f).mp hf.1)
  comm U := by
    apply RepCat.hom_ext
    change halfMat W.2 U * (f ⊗ₖ (1 : Matrix U.V U.V K)) =
      ((1 : Matrix U.V U.V K) ⊗ₖ f) * halfMat Z.2 U
    rw [half_eq b hb,half_eq b hb]
    exact (natural_two (A := (letterOf b hb Z).A) (A' := (letterOf b hb W).A)
      (R := toAct b hb U.ρ) (R' := toAct b hb U.ρ) f 1 hf.2
      (fun _ => by rw [Matrix.one_mul,Matrix.mul_one])).symm

variable {U V : Letter.{0} t (read b)}
  (u : LeanK6.Simple.Iso (img b hb (F K H) Z) U)
  (v : LeanK6.Simple.Iso (img b hb (F K H) W) V)

def fromMat (f : Maps U V) : Z ⟶ W :=
  hom (v.g * f.val * u.f) (Maps.comp (Maps.comp v.hg f.property) u.hf)

theorem val_fromMat (f : Maps U V) : val u v (fromMat u v f) = f.val := by
  change v.f * (v.g * f.val * u.f) * u.g = _
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,v.fg,Matrix.one_mul,Matrix.mul_assoc,u.fg,Matrix.mul_one]

def coordinates : (Z ⟶ W) ≃ₗ[K] Maps U V :=
  LinearEquiv.ofBijective ((valLin u v).codRestrict (Maps U V) (val_maps u v))
    ⟨fun _ _ h => valLin_injective u v (congrArg Subtype.val h),
      fun f => ⟨fromMat u v f,Subtype.ext (val_fromMat u v f)⟩⟩

theorem coordinates_apply (f : Z ⟶ W) : (coordinates u v f).val = val u v f := rfl

end LeanK6.Divisibility.General
