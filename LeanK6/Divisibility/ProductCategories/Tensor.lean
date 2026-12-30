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
public import LeanK6.Divisibility.ProductCategories.Crossing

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

include hs be hbe he hse in
theorem tensorOn_pairs (X Y X' Y' : P) :
    Tile.TensorOn (L X.left) (L X.right) (L Y.left) (L Y.right)
      (L X'.left) (L X'.right) (L Y'.left) (L Y'.right) := by
  intro a c u v
  let := (C₀).structureOn
  let a₀ : X.left ⟶ X'.left := General.hom (b:=b) (hb:=hb) a.val a.property
  let c₀ : X.right ⟶ X'.right := General.hom (b:=b) (hb:=hb) c.val c.property
  let u₀ : Y.left ⟶ Y'.left := General.hom (b:=b) (hb:=hb) u.val u.property
  let v₀ : Y.right ⟶ Y'.right := General.hom (b:=b) (hb:=hb) v.val v.property
  have h := ((C₀).tensor_map (Pair.pure X X' a₀ c₀) (Pair.pure Y Y' u₀ v₀)).symm.trans
    ((G).congr_map (tensor_reversed b hb hs be hbe he hse X X' Y Y' a₀ c₀ u₀ v₀))
  have e := congrArg (fun f => RepCat.mat f.f) h
  simp only [mat_comp_f,centered,Pair.pure] at e
  erw [mat_tensorator b hb hs be hbe he hse X' Y',mat_tensorator_inv b hb hs be hbe he hse X Y,
    mat_tensor_f,forget_pairMap,forget_pairMap,forget_pairMap] at e
  exact e

include hb hs be hbe he hse in
theorem tensor_rule : Tile.TensorRule t (read b) := by
  intro M N U' V' M' N' U'' V''
  have h := tensorOn_pairs b hb hs be hbe he hse
    ⟨center b hb hs M,center b hb hs N⟩ ⟨center b hb hs U',center b hb hs V'⟩
    ⟨center b hb hs M',center b hb hs N'⟩ ⟨center b hb hs U'',center b hb hs V''⟩
  change Tile.TensorOn (letterOf b hb (center b hb hs M)) (letterOf b hb (center b hb hs N))
    (letterOf b hb (center b hb hs U')) (letterOf b hb (center b hb hs V'))
    (letterOf b hb (center b hb hs M')) (letterOf b hb (center b hb hs N'))
    (letterOf b hb (center b hb hs U'')) (letterOf b hb (center b hb hs V'')) at h
  simpa only [letter_center] using h

end LeanK6.Divisibility.ProductCenter
end
