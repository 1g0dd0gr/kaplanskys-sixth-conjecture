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

public import LeanK6.ColoredSpheres.RelativeHomology.Coefficients
public import LeanK6.ColoredSpheres.RelativeHomology.Sides
public import LeanK6.ColoredSpheres.RelativeHomology.ReadingField

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
The Hochschild corner identities follow by comparing four-point and five-point germs
on their overlaps.
-/
noncomputable section
open Module TensorProduct LinearMap HopfAlgebra Coalgebra
namespace LeanK6.PeriodMaps.Unpack
open LeanK6.ColoredSpheres.Bar
open scoped LeanK6.ColoredSpheres.Bar
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 5000
universe u v
variable {k : Type u} {B : Type v} [Field k] [Ring B] [Algebra k B]
open LeanK6.TraceBounds.AntipodeTrace LeanK6.ColoredSpheres Braid.RibbonOperators InvariantIntegral
variable {J : Type*} [Ring J] [HopfAlgebra k J] (τ : J →ₐ[k] Module.End k B)


open LeanK6.PeriodMaps.Atlas LeanK6.PeriodMaps.Pentagon
open scoped unitInterval
variable {L : Type*} [Field L] [Algebra k L] {Ω : Type*}
  (D : Form I (Payload k B 3 →ₗ[k] L) Ω)
  (w : Payload k B 4)

def probe (x : Payload k B 3) : (Payload k B 3 →ₗ[k] L) →+ L where
  toFun f := f x
  map_zero' := rfl
  map_add' _ _ := rfl

def Sides : Prop :=
  ∃ H : Form Point L Point,
    Form.Agree D H (probe (face k B 3 0 w)) (parameter 0) ea ∧
    Form.Agree D H (probe (face k B 3 1 w)) (parameter 1) ab ∧
    Form.Agree D H (probe (face k B 3 2 w)) (parameter 2) bc ∧
    Form.Agree D H (probe (face k B 3 3 w)) (parameter 3) cd ∧
    Form.Agree D H (probe (lastFace k B 3 w)) (parameter 4) de

theorem side_read (H : Form Point L Point) {p q : Point} {i : Fin 5} {z : Path p q}
    {x : Payload k B 3} (h : Form.Agree D H (probe x) (parameter i) z) :
    (Form.read D standard) x = Form.read H z := by
  rw [← Form.read_hom D (parameter_eq i)]
  exact h.readings _ _ _ _ _

theorem Sides.corners (h : Sides D w) : cornersL (Form.read D standard) w := by
  obtain ⟨H,h₁,h₂,h₃,h₄,h₅⟩ := h
  have ea' := side_read D H h₁
  have ab' := side_read D H h₂
  have bc' := side_read D H h₃
  have cd' := side_read D H h₄
  have de' := side_read D H h₅
  have roads : Form.read H de + Form.read H bc + Form.read H ea =
      Form.read H ab + Form.read H cd := congrArg Multiplicative.toAdd (edge_products H)
  refine ⟨0,Form.read H de,Form.read H de + Form.read H bc,
    Form.read H ab + Form.read H cd,Form.read H ab,?_,?_,?_,?_,?_⟩
  · rw [ea',← roads]; abel
  · rw [ab',sub_zero]
  · rw [bc']; abel
  · rw [cd']; abel
  · rw [de',sub_zero]

end LeanK6.PeriodMaps.Unpack

