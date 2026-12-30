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

public import LeanK6.Moduli.Stacks.GeneralForms.Neighborhood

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

namespace Neighborhood

variable (C : Neighborhood A) (E : LocalSystem A.Orb) (b c : E.Z)

abbrev Coordinates := Std (Module.finrank ℂ (E.fiber (C.plot.pt 0)))
abbrev Directions := C.U × C.V

def primitive (p x : C.V) := coords (E.fiber (C.plot.pt p)) (C.plot.potential E b p x)

def Smooth : Prop := ∀ p, ContDiffOn ℝ 1 (C.primitive E b p) C.U

def slope (t : C.Directions) : C.Coordinates E :=
  fderiv ℝ (C.primitive E b 0) t.1.val t.2

variable {C E b c}

theorem Smooth.regular (h : C.Smooth E b) : C.Regular E b :=
  fun x hx => ((h x).contDiffAt (C.opens.mem_nhds hx)).differentiableAt one_ne_zero

theorem Smooth.continuous (h : C.Smooth E b) : Continuous (C.slope E b) := by
  have d := ((h 0).continuousOn_fderiv_of_isOpen C.opens le_rfl).comp_continuous
    (continuous_subtypeVal.comp (continuous_fst (Y := C.V))) (fun t => t.1.property)
  exact d.clm_apply continuous_snd

theorem Smooth.sub (h : C.Smooth E b) (k : C.Smooth E c) : C.Smooth E (b-c) := by
  intro p
  have e : C.primitive E (b-c) p = fun y => C.primitive E b p y - C.primitive E c p y :=
    funext fun _ => map_sub (coords _) _ _
  rw [e]
  exact (h p).sub (k p)

theorem Smooth.slope_sub (h : C.Smooth E b) (k : C.Smooth E c) (t : C.Directions) :
    C.slope E (b-c) t = C.slope E b t - C.slope E c t := by
  have e : C.primitive E (b-c) 0 = fun y => C.primitive E b 0 y - C.primitive E c 0 y :=
    funext fun _ => map_sub (coords _) _ _
  unfold slope
  rw [e]
  have hd := ((h 0).contDiffAt (C.opens.mem_nhds t.1.property)).differentiableAt one_ne_zero
  have kd := ((k 0).contDiffAt (C.opens.mem_nhds t.1.property)).differentiableAt one_ne_zero
  exact DFunLike.congr_fun (hd.hasFDerivAt.sub kd.hasFDerivAt).fderiv t.2

theorem Smooth.slope_eq (h : C.Smooth E b) (x : C.U) (v : C.V) :
    C.slope E b (x,v) = coords _ (E.T (C.plot.edge 0 x) (C.plot.form E b x v)) := by
  rw [← (C.plot.recenter E b 0 x (h.regular x x.property)).2,coordinates]
  rfl

theorem Smooth.zero_of_slope (h : C.Smooth E b) (hz : ∀ t, C.slope E b t = 0) : C.ZeroForm E b := by
  intro x hx v
  have eq := (h.slope_eq ⟨x,hx⟩ v).symm.trans (hz _)
  have tz := (LinearEquiv.map_eq_zero_iff _).mp eq
  exact (E.parallel_T _ _).symm.trans ((congrArg (E.parallel _) tz).trans (map_zero _))

end Neighborhood


end LeanK6.Divisibility.GeneralForms
end
