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
public import LeanK6.Divisibility.ProductCategories.RepMonoidalPairing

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

variable {E : Type} [Ring E] [HopfAlgebra K E]
  (be : Basis (ι × ι) K E) (hbe : Fits be (times t t))
  (he : read be = grid (read b) (cop (read b)))

open Functor.LaxMonoidal

local notation "𝓔" => RepCat K E
local notation "𝓟" => Pair K 𝒞
local notation "O" => ordinary b hb be hbe
local notation "P₀" => plain b hb be hbe he
local notation "W" => pairing K 𝒞

abbrev shapes (X : 𝒞 × 𝓓) : 𝓟 := ⟨X.1, ((Q).inverse.obj X.2).unmop⟩

local notation "S" => shapes b hb hs

def external : 𝒞 × 𝓓 ⥤ 𝓔 :=
  (𝟭 𝒞).prod (Q).inverse ⋙ W ⋙ O

local notation "L" => external b hb hs be hbe

@[instance_reducible]
def externalMonoidal : (L).Monoidal := by
  letI := (P₀).structureOn
  letI := (P₀).monoidal
  letI := pairingMonoidal b hb be hbe he
  exact inferInstanceAs (((𝟭 𝒞).prod (Q).inverse ⋙ W ⋙ O).Monoidal)

theorem external_basis (X : 𝒞 × 𝓓) (i j : ι) :
    ((L).obj X).ρ (be (i,j)) = X.1.ρ (b i) ⊗ₖ (@RepCat.ρ K H _ _ (J) X.2) (b j) :=
  outer_basis b hb be hbe (S X) i j

theorem external_map {X Y : 𝒞 × 𝓓} (f : X ⟶ Y) :
    RepCat.mat ((L).map f) = RepCat.mat f.1 ⊗ₖ @RepCat.mat K H _ _ (J) _ _ f.2 :=
  outerMap_pure b hb be hbe (X := S X) (Y := S Y) f.1 ((Q).inverse.map f.2).unmop

theorem compatible (X Y : 𝒞 × 𝓓) :
    letI := externalMonoidal b hb hs be hbe he
    μ (L) X Y = ((P₀).μ (S X) (S Y)).hom ≫
      (O).map (Pair.pure ((S X).reversed (S Y)) (S (X ⊗ Y))
        (𝟙 (X.1 ⊗ Y.1)) (μ (Q).inverse X.2 Y.2).unmop) := by
  let := externalMonoidal b hb hs be hbe he
  change (((P₀).μ (S X) (S Y)).hom ≫ (O).map (𝟙 _)) ≫ _ = _
  rw [(O).map_id, Category.comp_id]
  rfl

theorem external_tensorator (X Y : 𝒞 × 𝓓) :
    letI := externalMonoidal b hb hs be hbe he
    RepCat.mat (μ (L) X Y) = Rep.shift K
      (Equiv.prodProdProdComm (S X).left.V (S X).right.V (S Y).left.V (S Y).right.V) := by
  let := externalMonoidal b hb hs be hbe he
  rw [compatible b hb hs be hbe he, RepCat.mat_comp, plain_mat_μ]
  erw [outerMap_pure b hb be hbe (X := (S X).reversed (S Y)) (Y := S (X ⊗ Y))
    (𝟙 (X.1 ⊗ Y.1)) (μ (Q).inverse X.2 Y.2).unmop]
  erw [RepCat.mat_id (X.1 ⊗ Y.1), inverse_matrix_flip b hb hs X.2 Y.2, ← RepCat.shift_refl, RepCat.shift_kron,
    RepCat.shift_mul_shift]
  rfl

theorem external_unitor :
    letI := externalMonoidal b hb hs be hbe he
    RepCat.mat (ε (L)) = Rep.shift K unitPair.symm := by
  let := externalMonoidal b hb hs be hbe he
  change RepCat.mat (((P₀).ε.hom ≫ (O).map (𝟙 _)) ≫
    (O).map (Pair.pure Pair.one (S (𝟙_ (𝒞 × 𝓓)))
      (𝟙 (𝟙_ 𝒞)) (ε (Q).inverse).unmop)) = _
  rw [(O).map_id, Category.comp_id, RepCat.mat_comp]
  erw [outerMap_pure b hb be hbe (X := Pair.one) (Y := S (𝟙_ (𝒞 × 𝓓)))
    (𝟙 (𝟙_ 𝒞)) (ε (Q).inverse).unmop]
  erw [RepCat.mat_id (𝟙_ 𝒞), inverse_matrix_unit b hb hs, Matrix.one_kronecker_one, Matrix.one_mul]
  rfl

end Copposite

end LeanK6.Divisibility.ProductCenter
end
