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
public import LeanK6.Divisibility.ProductCategories.Additive
public import LeanK6.Divisibility.ProductCategories.RepMonoidalCenter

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
set_option maxHeartbeats 1280000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section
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
local notation "P" => Pair K 𝒦
local notation "G" => pairs b hb hs be hbe he hse
local notation "C₀" => centered b hb hs be hbe he hse
local notation "E₁" => centerEquivalence b hb hs be hbe he hse
local notation "J" => Mat_.embedding P

def centerEmbedding : (J) ⋙ (E₁).functor ≅ G :=
  letI := finiteSums be hbe hse
  Mat_.embeddingLiftIso G

@[instance_reducible]
def centerEmbeddingBraided :
    letI := (C₀).structureOn
    letI := (C₀).braided
    letI := AdditiveProduct.tensor (E₁)
    letI := AdditiveProduct.braiding (E₁)
    (J).Braided := by
  letI := (C₀).structureOn
  letI := (C₀).braided
  letI := (C₀).mapBraided
  exact AdditiveProduct.braidedInsert (E₁) (J) (G) (centerEmbedding b hb hs be hbe he hse)

theorem centerEmbedding_monoidal :
    letI := (C₀).structureOn
    letI := (C₀).braided
    letI := AdditiveProduct.tensor (E₁)
    letI := AdditiveProduct.braiding (E₁)
    letI := AdditiveProduct.forwardBraided (E₁)
    letI := centerEmbeddingBraided b hb hs be hbe he hse
    NatTrans.IsMonoidal (centerEmbedding b hb hs be hbe he hse).hom := by
  let := (C₀).structureOn
  let := (C₀).monoidal
  exact AdditiveProduct.compatible (E₁) (J) (G) (centerEmbedding b hb hs be hbe he hse)

end

variable {p : ℕ} [Fact p.Prime] {H E : Type} [Ring H] [HopfAlgebra (Local p) H]
  [Ring E] [HopfAlgebra (Local p) E]
  (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
  (hse : Function.Involutive (HopfAlgebra.antipode (Local p) (A := E)))

local notation "K" => Local p
local notation "𝓔" => RepCat K E
local notation "𝓟" => Pair K (RepCat K H)
section
variable {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (x : Basis (BlockIx d) (Local p) H) (hx : Fits x (matrixTable d))
  (y : Basis (BlockIx d × BlockIx d) (Local p) E)
  (hy : Fits y (times (matrixTable d) (matrixTable d)))
  (e : read y = grid (read x) (cop (read x)))

local notation "CE" => centerEquivalence x hx hs y hy e hse
local notation "OE" => ordinaryEquivalence x hx y hy
local notation "ι₀" => Mat_.embedding 𝓟
local notation "O₀" => ordinary x hx y hy
local notation "q₀" => plain x hx y hy e
local notation "W" => Functor.mapMat_ (erasePairs K H)
local notation "S₀" => productForgetSquare x hx hs y hy e hse
local notation "T₀" => Equivalence.functor (CE) ⋙ Center.forget 𝓔

def ordinaryEmbedding : (ι₀) ⋙ (OE).functor ≅ O₀ :=
  letI := repSums K E
  Mat_.embeddingLiftIso O₀

@[instance_reducible]
def ordinaryEmbeddingMonoidal :
    letI := (q₀).structureOn
    letI := AdditiveProduct.tensor (OE)
    (ι₀).Monoidal := by
  letI := (q₀).structureOn
  letI := (q₀).monoidal
  exact AdditiveProduct.insert (OE) (ι₀) (O₀) (ordinaryEmbedding x hx y hy)

theorem ordinaryEmbedding_monoidal :
    letI := (q₀).structureOn
    letI := AdditiveProduct.tensor (OE)
    letI := AdditiveProduct.forward (OE)
    letI := ordinaryEmbeddingMonoidal x hx y hy e
    NatTrans.IsMonoidal (ordinaryEmbedding x hx y hy).hom := by
  let := (q₀).structureOn
  let := (q₀).monoidal
  exact AdditiveProduct.compatible (OE) (ι₀) (O₀) (ordinaryEmbedding x hx y hy)

@[instance_reducible]
def productForgetMonoidal :
    letI := AdditiveProduct.tensor (CE)
    letI := AdditiveProduct.tensor (OE)
    (W).Monoidal := by
  letI := AdditiveProduct.tensor (CE)
  letI := AdditiveProduct.forward (CE)
  exact AdditiveProduct.insert (OE) (W) (T₀) (S₀).symm

theorem productForgetSquare_monoidal :
    letI := AdditiveProduct.tensor (CE)
    letI := AdditiveProduct.tensor (OE)
    letI := AdditiveProduct.forward (CE)
    letI := AdditiveProduct.forward (OE)
    letI := productForgetMonoidal hs hse x hx y hy e
    NatTrans.IsMonoidal (S₀).hom := by
  let := AdditiveProduct.tensor (CE)
  let := AdditiveProduct.tensor (OE)
  let := AdditiveProduct.forward (CE)
  let := AdditiveProduct.forward (OE)
  let := productForgetMonoidal hs hse x hx y hy e
  have : NatTrans.IsMonoidal (S₀).symm.hom :=
    AdditiveProduct.compatible (OE) (W) (T₀) (S₀).symm
  exact inferInstanceAs (NatTrans.IsMonoidal (S₀).symm.inv)

end

end LeanK6.Divisibility.ProductCenter
end
