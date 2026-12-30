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
public import LeanK6.Divisibility.DiagonalAction.ActionPairs
public import Mathlib.Algebra.Category.ModuleCat.Biproducts

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.DiagonalAction
open CategoryTheory MonoidalCategory Module
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.TraceBounds LeanK6.TraceBounds.External LeanK6.TraceBounds.Plank
open LeanK6.Statements.Fusion LeanK6.IntegralTensors.RegularMeridian LeanK6.RegularTrace
open scoped Kronecker TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5500

section
variable (K H : Type) [Field K] [Ring H] [HopfAlgebra K H]

def underlying : RepCat K H ⥤ ModuleCat.{0} K where
  obj R := ModuleCat.of K (R.V → K)
  map f := ModuleCat.ofHom (Matrix.mulVecLin (RepCat.mat f))
  map_id R := ModuleCat.hom_ext (by rw [ModuleCat.hom_ofHom,RepCat.mat_id,
    Matrix.mulVecLin_one,ModuleCat.hom_id])
  map_comp f g := ModuleCat.hom_ext (by rw [ModuleCat.hom_ofHom,RepCat.mat_comp,
    Matrix.mulVecLin_mul,ModuleCat.hom_comp,ModuleCat.hom_ofHom,ModuleCat.hom_ofHom])

theorem underlying_map {R S : RepCat K H} (f : R ⟶ S) :
    ((underlying K H).map f).hom = Matrix.mulVecLin (RepCat.mat f) := rfl

instance : (underlying K H).Additive where
  map_add {_ _} {f g} := ModuleCat.hom_ext (by rw [underlying_map,RepCat.mat_add,
    Matrix.mulVecLin_add,ModuleCat.hom_add,underlying_map,underlying_map])

instance : (underlying K H).Linear K where
  map_smul f a := ModuleCat.hom_ext (by
    rw [underlying_map,RepCat.mat_smul,ModuleCat.hom_smul,underlying_map]
    exact map_smul Matrix.toLin' _ _)

def forgetUnit (V : Type) [Fintype V] [DecidableEq V] :
    ModuleCat.of K (V × Unit → K) ≅ ModuleCat.of K (V → K) where
  hom := ModuleCat.ofHom (Matrix.mulVecLin (Rep.shift K (Equiv.prodPUnit V)))
  inv := ModuleCat.ofHom (Matrix.mulVecLin (Rep.shift K (Equiv.prodPUnit V).symm))
  hom_inv_id := by
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_comp,ModuleCat.hom_ofHom,ModuleCat.hom_ofHom,← Matrix.mulVecLin_mul,
      RepCat.shift_mul_shift,Equiv.self_trans_symm,RepCat.shift_refl,
      Matrix.mulVecLin_one,ModuleCat.hom_id]
  inv_hom_id := by
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_comp,ModuleCat.hom_ofHom,ModuleCat.hom_ofHom,← Matrix.mulVecLin_mul,
      RepCat.shift_mul_shift,Equiv.symm_trans_self,RepCat.shift_refl,
      Matrix.mulVecLin_one,ModuleCat.hom_id]

end

end LeanK6.Divisibility.DiagonalAction
end
