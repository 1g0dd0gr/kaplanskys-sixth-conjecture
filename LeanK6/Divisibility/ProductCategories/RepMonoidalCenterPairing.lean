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
public import LeanK6.Divisibility.ProductCategories.RepMonoidalCenter
public import LeanK6.Divisibility.ProductCategories.RepMonoidalBraiding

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
local notation "G" => pairs b hb hs be hbe he hse
local notation "O" => ordinary b hb be hbe
local notation "P₀" => plain b hb be hbe he
local notation "C₀" => centered b hb hs be hbe he hse
local notation "U" => erasePairs K H

open MonoidalOpposite
local notation "W" => pairing K 𝒦

@[instance_reducible]
def centerPairingMonoidal :
    letI := (C₀).structureOn
    (W).Monoidal :=
  Pairing.monoidal (F := G) (C₀).μ (C₀).ε
    (tensor_reversed b hb hs be hbe he hse)
    (associator_reversed b hb hs be hbe he hse)
    (left_reversed b hb hs be hbe he hse)
    (right_reversed b hb hs be hbe he hse)

@[instance_reducible]
def centerPairingBraided :
    letI := productBraiding 𝒦
    letI := (C₀).structureOn
    letI := (C₀).braided
    (W).Braided :=
  Pairing.braided (F := G) (C₀).μ (C₀).ε (centerPairingMonoidal b hb hs be hbe he hse)
    (fun _ _ => rfl) (braid_reversed b hb hs be hbe he hse)

end LeanK6.Divisibility.ProductCenter
end
