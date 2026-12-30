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

public import LeanK6.Rigidity.SphereRepresentations
public import LeanK6.TensorNorms.FiniteSubsets.Bundle
public import LeanK6.LinkInvariants.RibbonTangles.BraidClosure.Word
public import LeanK6.InvariantTensors.Contractions.Ambient
@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 7800

namespace LeanK6.Statements
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators LeanK6.TraceBounds LeanK6.TraceBounds.AntipodeTrace
open BuildDouble BuildDouble.OrdinaryChange LeanK6.IntegralTensors
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Sphere LeanK6.PeriodMaps.Sphere.Geo
open SphericalChart LocalSystems.Common Padding LeanK6.AllWords LeanK6.Ribbon LeanK6.TracePairing
open LeanK6.IntegralTensors.RegularMeridian.BraidClosure LeanK6.Exhaust LeanK6.IntegralTensors.Orbit

local notation "Q̄" => AlgebraicClosure ℚ

section Closed
variable {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (f : Q̄ →+* ℂ) (p : ℕ) [Fact p.Prime]
  {J₀ Jc Jp : Type*} [Ring J₀] [Ring Jc] [Ring Jp]
  [HopfAlgebra Q̄ J₀] [HopfAlgebra ℂ Jc] [HopfAlgebra (PadicAlgCl p) Jp]
  (e₀ : J₀ ≃ₐ[Q̄] SplitAlg Q̄ d) (T₀ : Crossing Q̄ J₀)
  (ec : Jc ≃ₐ[ℂ] SplitAlg ℂ d) (Tc : Crossing ℂ Jc)
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A:=Jc)))
  (units : ∀ (w : List (Fin n)) (g : DiskBraids.colored w), UnitEigen (artinAction ec Tc w g))
  (e : Jp ≃ₐ[PadicAlgCl p] SplitAlg (PadicAlgCl p) d) (T : Crossing (PadicAlgCl p) Jp)
  (Dc : WordChange f e₀ ec T₀ Tc) (Dp : WordChange (localEmbedding p) e₀ e T₀ T)

/-- The values of closed braids, with a framing factor θ, are integral. -/
def BraidIntegral : Prop :=
  ∀ (w : List (Fin n)) (β : (word e w).X ≃ₗ[PadicAlgCl p] (word e w).X),
    Moves e T (p:=w) (q:=w) β → ∀ (θ : PadicAlgCl p) (r : ℕ), 0 < r → θ ^ r = 1 →
      AtLeast (finiteValue p) 0 (θ * LinearMap.trace (PadicAlgCl p) _ β.toLinearMap)

variable {p e T} in
omit [∀ i, NeZero (d i)] in
theorem BraidIntegral.closures (h : BraidIntegral p e T) :
    Closures e T (AtLeast (finiteValue p) 0) where
  zero := Or.inl rfl
  add := fun hx hy => finiteValue_nonarch p 0 _ _ hx hy
  closed w β hβ := by simpa only [one_mul] using h w β hβ 1 1 Nat.one_pos (one_pow _)
end Closed

end LeanK6.Statements
end
