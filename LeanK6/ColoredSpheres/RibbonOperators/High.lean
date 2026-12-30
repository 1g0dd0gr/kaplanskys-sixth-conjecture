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

public import LeanK6.ColoredSpheres.RibbonOperators.Full
public import LeanK6.ColoredSpheres.RibbonOperators.Fixed
public import LeanK6.ColoredSpheres.RibbonOperators.FinitenessOverInvariants

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 880000
set_option synthInstance.maxSize 5600
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5000

/-! §§3.2–3.4. High-content Hochschild chains of the doubled disk algebra. -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.PeriodMaps.Sphere
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.GroundField
open Unpack InvariantIntegral LeanK6.ColoredSpheres.Bar
open scoped LeanK6.ColoredSpheres.Bar

universe u v
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]
  {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[k] SplitAlg k d) (T : Crossing k J)
  (hs : Function.Involutive (antipode k (A:=J)))
local notation "𝓣" => T.doubled hs
local notation "𝓑" => DiskAlg (diagonal e) 𝓣

def HighChains (R : Type u) [CommRing R] [Algebra k R] [Algebra R 𝓑] [IsScalarTower k R 𝓑] :
    Prop :=
  ∃ m, ∀ α : Fin n → ℕ, (∀ i, m ≤ α i) → ∀ z : Chains k 𝓑 3,
    concentrated (diagonal e) 𝓣 α z → tens k 𝓑 (differential k 𝓑 3) z = 0 →
      Covered k 𝓑 R z

end LeanK6.PeriodMaps.Sphere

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

open LeanK6.PeriodMaps LeanK6.TraceBounds.AntipodeTrace
variable [IsAlgClosed k] [CharZero k]

theorem disk_high (ht : Function.Surjective (T.doubled hs).drinfeld) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (_ : Algebra R B)
      (_ : IsScalarTower k R B), (∀ r : R, algebraMap R B r ∈ invSpace χ) ∧
        Sphere.HighChains e T hs R := by
  obtain ⟨R,R₀,R₁,R₂,R₃,hinv,hall,hinj⟩ := fixed_exists C 𝓣
  letI := R₀
  letI := R₁
  letI := R₂
  letI := R₃
  haveI : Module.Finite k J := Module.Finite.of_basis (splitBasis e)
  have h₂ := Crossing.prod_involutive hs
  haveI : IsSemisimpleRing (D) := LeanK6.TraceBounds.semisimple_of_involutive h₂
  obtain ⟨hR,hB⟩ := Tails.finite (disk_generated C 𝓣) (disk_braided C 𝓣) h₂ R hinj hall
  haveI := hR
  haveI := hB
  exact ⟨R,R₀,R₁,R₂,R₃,hinv,disk_high_local e T hs ht R hinv hall hinj⟩

end RibbonOperators
end LeanK6.ColoredSpheres.Braid
end
