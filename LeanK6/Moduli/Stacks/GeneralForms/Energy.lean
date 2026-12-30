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

public import LeanK6.Moduli.Stacks.GeneralForms.Field

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open LeanK6.PeriodMaps.Harmonic.Elliptic
open ClosedHermitianForm (coords)
open Topology Filter Metric Set
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal

namespace LeanK6.Divisibility.GeneralForms


open MeasureTheory
variable {A : Orbifold.Atlas} {I : Type*}

structure Density (C : Neighborhood A) (E : LocalSystem A.Orb) where
  [meas : MeasurableSpace C.Directions]
  μ : Measure C.Directions
  [full : μ.IsOpenPosMeasure]
  H : C.U → C.Coordinates E →ₗ[ℝ] C.Coordinates E →ₗ[ℝ] ℝ
  positive : ∀ x u, u ≠ 0 → 0 < H x u u
  continuous : Continuous (fun t : C.U × C.Coordinates E × C.Coordinates E =>
    H t.1 t.2.1 t.2.2)

namespace Density

variable {C : Neighborhood A} {E : LocalSystem A.Orb} (D : Density C E) (b c : E.Z)

def pairing (t : C.Directions) := D.H t.1 (C.slope E b t) (C.slope E c t)

def FinitePair : Prop :=
  letI := D.meas
  Integrable (D.pairing b c) D.μ

def integral : ℝ :=
  letI := D.meas
  ∫ t, D.pairing b c t ∂D.μ

theorem nonneg : 0 ≤ D.pairing b b := by
  intro t
  change 0 ≤ D.H t.1 (C.slope E b t) (C.slope E b t)
  by_cases e : C.slope E b t = 0
  · rw [e,map_zero]
  exact (D.positive _ _ e).le

theorem pos : 0 ≤ D.integral b b := by
  let := D.meas
  exact integral_nonneg (D.nonneg b)

theorem vanishing (hb : C.Smooth E b) (fin : D.FinitePair b b) (zero : D.integral b b = 0) :
    C.ZeroForm E b := by
  let := D.meas
  let := D.full
  have ae : D.pairing b b =ᵐ[D.μ] 0 := (integral_eq_zero_iff_of_nonneg (D.nonneg b) fin).mp zero
  have cont : Continuous (D.pairing b b) := D.continuous.comp
    (continuous_fst.prodMk (hb.continuous.prodMk hb.continuous))
  have h := (cont.ae_eq_iff_eq D.μ continuous_const).mp ae
  refine hb.zero_of_slope fun t => by_contra (fun e => ?_)
  have z : D.H t.1 (C.slope E b t) (C.slope E b t) = 0 := congrFun h t
  exact (D.positive _ _ e).ne' z

theorem subtract (k : E.Z) (hb : C.Smooth E b) (hc : C.Smooth E c)
    (bf : D.FinitePair b k) (cf : D.FinitePair c k) :
    D.FinitePair (b-c) k ∧ D.integral (b-c) k = D.integral b k - D.integral c k := by
  let := D.meas
  have e : D.pairing (b-c) k = D.pairing b k - D.pairing c k := by
    funext t
    rw [pairing,hb.slope_sub hc,map_sub]
    rfl
  unfold FinitePair integral
  rw [e]
  exact ⟨Integrable.sub bf cf,integral_sub bf cf⟩

end Density


end LeanK6.Divisibility.GeneralForms
end
