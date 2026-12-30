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
public import LeanK6.Divisibility.DiagonalAction.ActionTrace
public import LeanK6.Divisibility.DiagonalAction.ActionUnitForm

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
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5500

variable {K H E : Type} [Field K] [Ring H] [HopfAlgebra K H] [Ring E] [HopfAlgebra K E]
local notation "𝓒" => RepCat K H
open LeanK6.TraceBounds.Diagonal
open LeanK6.TraceBounds.Plank.SurfaceSummands
variable {n : ℕ} {d : Fin n → ℕ} (b : Basis (BlockIx d) K H) (hb : Fits b (matrixTable d))
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
  (be : Basis (BlockIx d × BlockIx d) K E) (hbe : Fits be (times (matrixTable d) (matrixTable d)))
  (he : read be = grid (read b) (cop (read b))) [hd : ∀ i, NeZero (d i)]
local notation "B₀" => diagonal b hb be hbe
local notation "U₀" => fixed b hb be hbe he (𝟙_ 𝓒)

open ProductCenter
open scoped Matrix

local notation "L₀" => operator b hb hs be hbe he

variable {U : RepCat K H} (t : 𝟙_ (RepCat K E) ⟶ input b hb be hbe U)

def inserted : B₀ ⟶ B₀ :=
  (λ_ B₀).inv ≫ t ▷ B₀ ≫ L₀ U

theorem inserted_entry (i j : BlockIx d) :
    RepCat.mat (inserted b hb hs be hbe he t) i j =
      ∑ x : U.V × U.V, RepCat.mat t x () * RepCat.mat (L₀ U) i (x,j) := by
  rw [inserted,RepCat.mat_comp,RepCat.mat_comp,RepCat.mat_left_inv,
    RepCat.mat_whiskerRight,Rep.mul_shift,Matrix.mul_apply]
  change ∑ x : (U.V × U.V) × BlockIx d, RepCat.mat (L₀ U) i x *
    (RepCat.mat t ⊗ₖ (1 : Matrix (BlockIx d) (BlockIx d) K)) x ((),j) = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [Matrix.one_apply]
  exact mul_comm _ _

theorem inserted_scalar :
    inserted b hb hs be hbe he t =
      (∑ x : U.V, RepCat.mat t (x,x) ()) • 𝟙 (B₀) := by
  apply (represent b hb hs be hbe he _).injective
  rw [inserted,represent_natural,represent_natural,represent_apply,operator_equation,target_wrap,
    ← Category.assoc ((U₀).map (t ▷ (B₀))),assoc_left,Category.assoc,
    wrap_unit b hb hs be hbe he U]
  rw [Linear.comp_smul,Linear.comp_smul,
    ← Category.assoc (assocIso b hb be hbe he _ _ _).hom,← assoc_unit,
    ← Category.assoc,← Functor.map_comp,Iso.inv_hom_id,map_smul,represent_apply]

end LeanK6.Divisibility.DiagonalAction
end
