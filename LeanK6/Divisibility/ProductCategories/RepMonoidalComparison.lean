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
public import LeanK6.Divisibility.ProductCategories.RepMonoidalCopProduct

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

local notation "L" => external b hb hs be hbe
local notation "S" => shapes b hb hs
abbrev asCop : 𝒞 × 𝒞ᴹᵒᵖ ⥤ 𝒞 × 𝓓 := (𝟭 𝒞).prod (Q).functor
local notation "R" => asCop b hb hs

theorem factorization : R ⋙ L = W ⋙ O := rfl

theorem map_flip (X Y : 𝒞 × 𝒞ᴹᵒᵖ) :
    RepCat.mat ((L).map (μ (R) X Y)) = Rep.shift K
      (Equiv.prodCongr (Equiv.refl (X.1.V × Y.1.V)) (Equiv.prodComm X.2.unmop.V Y.2.unmop.V)) := by
  refine (external_map b hb hs be hbe (μ (R) X Y)).trans ?_
  change ((1 : Matrix (X.1.V × Y.1.V) (X.1.V × Y.1.V) K) ⊗ₖ
    Rep.shift K (Equiv.prodComm X.2.unmop.V Y.2.unmop.V)) = _
  rw [← RepCat.shift_refl, RepCat.shift_kron]

theorem recovered_tensorator (X Y : 𝒞 × 𝒞ᴹᵒᵖ) :
    letI := externalMonoidal b hb hs be hbe he
    μ (R ⋙ L) X Y = ((P₀).μ ((W).obj X) ((W).obj Y)).hom := by
  let := externalMonoidal b hb hs be hbe he
  apply RepCat.hom_ext
  refine (RepCat.mat_comp (μ (L) ((R).obj X) ((R).obj Y)) ((L).map (μ (R) X Y))).trans ?_
  erw [map_flip b hb hs be hbe X Y, external_tensorator b hb hs be hbe he ((R).obj X) ((R).obj Y),
    RepCat.shift_mul_shift]
  rfl

theorem map_unit :
    RepCat.mat ((L).map (ε (R))) = (1 : Matrix (Unit × Unit) (Unit × Unit) K) := by
  refine (external_map b hb hs be hbe (ε (R))).trans ?_
  change ((1 : Matrix Unit Unit K) ⊗ₖ Rep.shift K (Equiv.refl Unit)) = _
  rw [RepCat.shift_refl, Matrix.one_kronecker_one]

theorem recovered_unitor :
    letI := externalMonoidal b hb hs be hbe he
    ε (R ⋙ L) = (P₀).ε.hom := by
  let := externalMonoidal b hb hs be hbe he
  apply RepCat.hom_ext
  refine (RepCat.mat_comp (ε (L)) ((L).map (ε (R)))).trans ?_
  erw [map_unit b hb hs be hbe, external_unitor b hb hs be hbe he, Matrix.one_mul]
  rfl

end Copposite

end LeanK6.Divisibility.ProductCenter
end
