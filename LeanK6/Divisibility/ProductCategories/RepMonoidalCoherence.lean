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
public import LeanK6.Divisibility.ProductCategories.RepMonoidal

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

variable {K H E ι : Type} [Field K] [Ring H] [HopfAlgebra K H]
  [Ring E] [HopfAlgebra K E] [Fintype ι] [DecidableEq ι] {t : Table ι}
  (b : Basis ι K H) (hb : Fits b t)
  (be : Basis (ι × ι) K E) (hbe : Fits be (times t t))
  (he : read be = grid (read b) (cop (read b)))

local notation "𝒞" => RepCat K H
local notation "𝓔" => RepCat K E
local notation "𝓟" => Pair K 𝒞
local notation "R" => outer b hb be hbe
local notation "O" => ordinary b hb be hbe
local notation "T" => outerMap b hb be hbe
local notation "P₀" => plain b hb be hbe he

theorem plain_mat_μ (X Y : 𝓟) :
    RepCat.mat ((P₀).μ X Y).hom = Rep.shift K (arrangement X Y) := rfl

theorem plain_mat_μ_inv (X Y : 𝓟) :
    RepCat.mat ((P₀).μ X Y).inv = Rep.shift K (arrangement X Y).symm := rfl

theorem plain_mat_ε_inv :
    RepCat.mat (P₀).ε.inv = Rep.shift K unitPair := rfl

theorem plain_associator_reversed (X Y Z : 𝓟) :
    letI := (P₀).structureOn
    (α_ X Y Z).hom =
      Pair.pure ((X.reversed Y).reversed Z) (X.reversed (Y.reversed Z))
        (α_ X.left Y.left Z.left).hom (α_ Z.right Y.right X.right).inv := by
  let := (P₀).structureOn
  apply (O).map_injective
  erw [(P₀).inductionData.associator_eq X Y Z]
  apply RepCat.hom_ext
  simp only [Constraints.inductionData, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
    RepCat.mat_comp, RepCat.mat_tensor, RepCat.mat_assoc, RepCat.mat_id]
  erw [outerMap_pure b hb be hbe (X := (X.reversed Y).reversed Z)
    (Y := X.reversed (Y.reversed Z))
    (α_ X.left Y.left Z.left).hom (α_ Z.right Y.right X.right).inv]
  simp only [plain_mat_μ, plain_mat_μ_inv, RepCat.mat_assoc, RepCat.mat_assoc_inv,
    ← RepCat.shift_refl, RepCat.shift_kron, RepCat.shift_mul_shift]
  rfl

theorem plain_left_reversed (X : 𝓟) :
    letI := (P₀).structureOn
    (λ_ X).hom = Pair.pure (Pair.one.reversed X) X (λ_ X.left).hom (ρ_ X.right).hom := by
  let := (P₀).structureOn
  apply (O).map_injective
  erw [(P₀).inductionData.leftUnitor_eq X]
  apply RepCat.hom_ext
  simp only [Constraints.inductionData, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
    RepCat.mat_comp, RepCat.mat_tensor, RepCat.mat_left, RepCat.mat_id]
  erw [outerMap_pure b hb be hbe (X := Pair.one.reversed X) (Y := X)
    (λ_ X.left).hom (ρ_ X.right).hom]
  simp only [plain_mat_μ_inv, plain_mat_ε_inv, RepCat.mat_left, RepCat.mat_right,
    ← RepCat.shift_refl, RepCat.shift_kron, RepCat.shift_mul_shift]
  rfl

theorem plain_right_reversed (X : 𝓟) :
    letI := (P₀).structureOn
    (ρ_ X).hom = Pair.pure (X.reversed Pair.one) X (ρ_ X.left).hom (λ_ X.right).hom := by
  let := (P₀).structureOn
  apply (O).map_injective
  erw [(P₀).inductionData.rightUnitor_eq X]
  apply RepCat.hom_ext
  simp only [Constraints.inductionData, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
    RepCat.mat_comp, RepCat.mat_tensor, RepCat.mat_right, RepCat.mat_id]
  erw [outerMap_pure b hb be hbe (X := X.reversed Pair.one) (Y := X)
    (ρ_ X.left).hom (λ_ X.right).hom]
  simp only [plain_mat_μ_inv, plain_mat_ε_inv, RepCat.mat_left, RepCat.mat_right,
    ← RepCat.shift_refl, RepCat.shift_kron, RepCat.shift_mul_shift]
  rfl

end LeanK6.Divisibility.ProductCenter
end
