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

public import LeanK6.ColoredSpheres.RibbonOperators.Stalk
public import LeanK6.ColoredSpheres.RibbonOperators.Lower
public import LeanK6.ColoredSpheres.RelativeHomology.HighLocal

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # Stalkwise Hochschild insertion at every point of positive content -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace RibbonOperators
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral
universe u v w
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]

variable {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[k] SplitAlg k d)
  (T : Crossing k J) (hs : Function.Involutive (antipode k (A:=J)))
local notation "D" => J ⊗[k] J
local notation "C" => diagonal e
local notation "𝓣" => T.doubled hs
local notation "B" => DiskAlg C 𝓣
local notation "χ" => diskAct C 𝓣

open LeanK6.PeriodMaps LeanK6.ColoredSpheres.Bar
variable [IsAlgClosed k] [CharZero k] (ht : Function.Surjective (T.doubled hs).drinfeld)

include ht in
theorem localized_disk
    (R : Type u) [CommRing R] [Algebra k R] [Algebra R B] [IsScalarTower k R B]
    [Algebra.FiniteType k R] [Module.Finite R B]
    (hinv : ∀ r : R, algebraMap R B r ∈ invSpace χ)
    (hall : ∀ x ∈ invSpace χ, ∃ r : R, algebraMap R B r = x)
    (hinj : Function.Injective (algebraMap R B))
    (m : Ideal R) [m.IsMaximal] (x : R) (hx : x ∉ m) (α : Fin n → ℕ)
    (hp : ∀ i, 0 < α i)
    (hw : ∀ t, scale C 𝓣 t (algebraMap R B x) = RibbonOperators.weight t α • algebraMap R B x) :
    Function.Surjective (LocalizedModule.map m.primeCompl (centralMap k R B 3)) := by
  haveI : Module.Finite k J := Module.Finite.of_basis (splitBasis e)
  have h₂ := Crossing.prod_involutive hs
  haveI : IsSemisimpleRing (D) := LeanK6.TraceBounds.semisimple_of_involutive h₂
  apply Stalk.at_full m χ (disk_compat C 𝓣) (diskAct_one C 𝓣) h₂ hinj hinv hall (generators e T hs) x hx _ 3
  intro _ _ σ H hc hx'
  exact disk_semisimple e T hs ht σ (Stalk.residue k B m) (Stalk.residue_onto m) H hc hx' α hp hw

include ht in
theorem disk_high_local
    (R : Type u) [CommRing R] [Algebra k R] [Algebra R B] [IsScalarTower k R B]
    [Algebra.FiniteType k R] [Module.Finite R B]
    (hinv : ∀ r : R, algebraMap R B r ∈ invSpace χ)
    (hall : ∀ x ∈ invSpace χ, ∃ r : R, algebraMap R B r = x)
    (hinj : Function.Injective (algebraMap R B)) :
    ∃ m, ∀ α : Fin n → ℕ, (∀ i, m ≤ α i) → ∀ z : Unpack.Chains k B 3,
      Unpack.concentrated C 𝓣 α z → tens k B (differential k B 3) z = 0 →
      Unpack.Covered k B R z :=
  Selection.high_local _ _ R hinv hall hinj (localized_disk e T hs ht R hinv hall hinj)

end RibbonOperators
end LeanK6.ColoredSpheres.Braid
