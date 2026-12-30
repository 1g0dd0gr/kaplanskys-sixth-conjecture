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

public import LeanK6.Rigidity.PeriodMaps.CentralRows
public import LeanK6.Rigidity.PeriodMaps.PrimitiveValues

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1130000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 175000

/-! Scalar naturality for the four-point restrictions. A fixed vector
in a raw block gives a flat section of the pullback of the original
sphere coefficient. -/
noncomputable section
namespace LeanK6.PeriodMaps.Family
open Module Cochain
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open Canonical
open scoped unitInterval

variable {k : Type} [Field k] {J : Type*} [Ring J] [HopfAlgebra k J]
  {ι : Type} [DecidableEq ι] {C : ι → Label k J} {T : Crossing k J}
  {α : ι → ℕ} {r : ℕ}
  {E : Type} [AddCommGroup E] [Module k E] {G : Type*} [Group G]
  {u : Period k G (Dual k E)}

local notation "A" => multiAction C T 3
local notation "W" => fun i => invSpace (Action.src A i)
local notation "𝕋" => (1 : Four.Framed r →* Module.End k k)

variable (d : CentralRows C T 3 α u (Four.Framed r) I)

def ScalarNaturality : Prop :=
  ∀ i, hits C T 3 α i → ∀ z : W i, ∀ h : ∀ g w, (d.a i).T g w z = w z,
    ∃ L : H1 𝕋 →ₗ[k] I → k, SumNatural (ρ := (d.a i).T) («σ» := 𝕋) (d.L i) L

theorem scalar_pullback (nat : ScalarNaturality d)
    (i : (bundles C T).index) (hi : hits C T 3 α i)
    (z : W i) (h : ∀ g w, (d.a i).T g w z = w z) :
    Nonempty (ScalarSection u (d.a i).period (d.L i) z) := by
  obtain ⟨a, ha⟩ := d.identify i hi
  obtain ⟨L, hL⟩ := nat i hi z h
  have fixed (g : Four.Framed r) (w : Dual k E) :
      u.T ((d.a i).f g) w (a z) = w (a z) := by
    have eq := LinearMap.congr_fun ((d.a i).flat g w) z
    rw [h, ha] at eq
    exact eq
  let c : FlatCoefficient u r := { f := (d.a i).f, x := a z, fixed := fixed }
  refine ⟨{
    a := c
    equiv := h
    reading := ?_
    lift := L
    shear := fun x y => Prod.ext rfl (funext (hL.shear (atVector z) h x y)) }⟩
  intro g
  change u.b ((d.a i).f g) (a z) = (d.a i).fiber (u.b ((d.a i).f g)) z
  rw [ha]
  rfl

end LeanK6.PeriodMaps.Family
