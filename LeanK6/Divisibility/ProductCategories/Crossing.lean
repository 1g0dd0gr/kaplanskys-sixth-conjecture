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
public import LeanK6.Divisibility.ProductCategories.ReverseMaps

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
set_option maxHeartbeats 1050000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {p : ℕ} [Fact p.Prime] {H E ι : Type} [Ring H] [HopfAlgebra (Local p) H]
  [Ring E] [HopfAlgebra (Local p) E] [Fintype ι] [DecidableEq ι] {t : Table ι}
  (b : Basis ι (Local p) H) (hb : Fits b t)
  (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
  (be : Basis (ι × ι) (Local p) E) (hbe : Fits be (times t t))
  (he : read be = grid (read b) (cop (read b)))
  (hse : Function.Involutive (HopfAlgebra.antipode (Local p) (A := E)))

local notation "K" => Local p
local notation "𝒞" => RepCat K H
local notation "𝒦" => Center (RepCat K H)
local notation "𝓔" => RepCat K E
local notation "𝓟" => Pair K 𝒞
local notation "P" => Pair K 𝒦
local notation "L" => img b hb (General.F K H)
local notation "G" => pairs b hb hs be hbe he hse
local notation "U" => pairLetter b hb hs be he

local notation "R" => outer b hb be hbe
local notation "O" => ordinary b hb be hbe

local notation "I" => pairIso b hb hs be hbe he hse
local notation "B" => frame b hb
local notation "𝓛" => Center (RepCat K E)

local notation "C₀" => centered b hb hs be hbe he hse
local notation "A" => asTile b hb
local notation "μ₀" => tensorator b hb hs be hbe he hse

theorem action_braiding (X Y : P) :
    RepCat.mat (β_ ((G).obj X) ((G).obj Y)).hom.f =
      cross (U X).A (U Y).R := by
  change cross (U X).A (toAct be hbe (rep be hbe (U Y).R).ρ) = _
  rw [rep_act]

theorem matrix_braiding (X Y : 𝒦) :
    RepCat.mat (β_ X Y).hom.f = cross (L X).A (L Y).R :=
  half_eq b hb X.2 Y.1

include hbe hse in
theorem conjugate (X Y : P) :
    perm K (Tile.axis hs he (A Y) (A X)) * cross ((A X).out hs he).A ((A Y).out hs he).R *
      perm K (Tile.axis hs he (A X) (A Y)).symm = Tile.overM be hs he (A X) (A Y) := by
  let := (C₀).structureOn
  let := (C₀).braided
  have h := ((C₀).braid_map X Y).symm.trans
    (congrArg (fun f : X ⊗ Y ⟶ Y ⊗ X => (G).map f) (braid_reversed b hb hs be hbe he hse X Y))
  have e := congrArg (fun f => RepCat.mat f.f) h
  simp only [mat_comp_f,centered,Pair.pure] at e
  erw [mat_tensorator b hb hs be hbe he hse Y X,mat_tensorator_inv b hb hs be hbe he hse X Y,
    action_braiding,forget_pairMap,matrix_braiding b hb,braiding_inv,inverse_half b hb hs] at e
  exact e

def crossingOn (S T S' T' : Letter.{0} t (read b)) : Prop :=
  let X : Tile b hb := ⟨S,T,.atom _,.atom _⟩
  let Y : Tile b hb := ⟨S',T',.atom _,.atom _⟩
  cross (X.out hs he).A (Y.out hs he).R * perm K (Tile.axis hs he X Y).symm =
    perm K (Tile.axis hs he Y X).symm * Tile.overM be hs he X Y

include hbe hse in
theorem crossingOn_pairs (X Y : P) : crossingOn b hb hs be he (L X.left) (L X.right) (L Y.left) (L Y.right) := by
  change cross ((A X).out hs he).A ((A Y).out hs he).R * perm K (Tile.axis hs he (A X) (A Y)).symm =
    perm K (Tile.axis hs he (A Y) (A X)).symm * Tile.overM be hs he (A X) (A Y)
  rw [← conjugate b hb hs be hbe he hse X Y,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,perm_inverse,Matrix.one_mul]

include hbe hse in
theorem braid_rule : Tile.BraidRule (hb:=hb) be hs he := by
  intro X Y
  have h := crossingOn_pairs b hb hs be hbe he hse (tilePair b hb hs X) (tilePair b hb hs Y)
  change crossingOn b hb hs be he
    (letterOf b hb (center b hb hs X.L)) (letterOf b hb (center b hb hs X.R))
    (letterOf b hb (center b hb hs Y.L)) (letterOf b hb (center b hb hs Y.R)) at h
  rw [letter_center,letter_center,letter_center,letter_center] at h
  exact h

end LeanK6.Divisibility.ProductCenter
end
