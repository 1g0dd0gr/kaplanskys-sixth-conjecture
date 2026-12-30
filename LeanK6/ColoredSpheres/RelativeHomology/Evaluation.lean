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

public import LeanK6.ColoredSpheres.RelativeHomology.Germs

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
Pulling primitives back along a projection of the four-slot coefficient space. The
pointwise lifting criterion preserves agreement of germs on each probe.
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
variable (N : Module.End k (Payload k B 3))

def projectAdd : (Payload k B 3 →ₗ[k] L) →+ (Payload k B 3 →ₗ[k] L) where
  toFun ξ := ξ.comp N
  map_zero' := rfl
  map_add' _ _ := rfl

def project : Form I (Payload k B 3 →ₗ[k] L) Ω :=
  D.post (projectAdd (L:=L) N)

theorem project_zero {x : Payload k B 3}
    (h : Form.ZeroAlong D (probe (N x)) standard) :
    Form.ZeroAlong (project D N) (probe x) standard :=
  h

theorem project_kill {x : Payload k B 3} (hx : N x = 0) :
    Form.ZeroAlong (project D N) (probe x) standard := by
  apply project_zero D N
  intro t i hi
  refine Filter.Eventually.of_forall (fun s => ?_)
  rw [hx]
  exact map_zero ((D.g i (standard s)).toAdd - (D.g i (standard t)).toAdd)

theorem project_symm {x y : Payload k B 3}
    (h : Form.Compare D D (probe (N x)) (probe (N y)) standard standard.symm) :
    Form.Compare (project D N) (project D N) (probe x) (probe y) standard standard.symm :=
  h

theorem project_equal {x y : Payload k B 3} (h : N x = N y) :
    Form.Compare (project D N) (project D N) (probe x) (probe y) standard standard := by
  change Form.Compare D D (probe (N x)) (probe (N y)) standard standard
  rw [h]
  intro t i j hi hj
  filter_upwards [standard.continuous.continuousAt.eventually (D.trans i j _ hi hj)] with s hs
  have eq := congrArg Multiplicative.toAdd (D.glue i j (standard t) (standard s) hs.symm)
  change -(D.g i (standard t)).toAdd + (D.g i (standard s)).toAdd =
    -(D.g j (standard t)).toAdd + (D.g j (standard s)).toAdd at eq
  rw [← sub_eq_neg_add, ← sub_eq_neg_add] at eq
  rw [eq]

theorem project_side (H : Form Point L Point) {p q : Point} {i : Fin 5} {z : Path p q}
    {x : Payload k B 3} (hx : N x = x) (h : Form.Agree D H (probe x) (parameter i) z) :
    Form.Agree (project D N) H (probe x) (parameter i) z := by
  change Form.Agree D H (probe (N x)) (parameter i) z
  rwa [hx]

theorem project_sides (w : Payload k B 4) (h : Sides D w)
    (h₀ : N (face k B 3 0 w) = face k B 3 0 w)
    (h₁ : N (face k B 3 1 w) = face k B 3 1 w)
    (h₂ : N (face k B 3 2 w) = face k B 3 2 w)
    (h₃ : N (face k B 3 3 w) = face k B 3 3 w)
    (h₄ : N (lastFace k B 3 w) = lastFace k B 3 w) :
    Sides (project D N) w := by
  obtain ⟨H,a,b,c,d,e⟩ := h
  exact ⟨H,project_side D N H h₀ a, project_side D N H h₁ b,
    project_side D N H h₂ c, project_side D N H h₃ d, project_side D N H h₄ e⟩

end LeanK6.PeriodMaps.Unpack

