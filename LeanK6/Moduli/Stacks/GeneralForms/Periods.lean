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

public import LeanK6.Moduli.Stacks.GeneralForms.Weak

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

variable {V W U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U]


open scoped Interval unitInterval

namespace Plot

variable {X : Type} [Groupoid.{0} X] (P : Plot X V) (E : LocalSystem X) (b : E.Z)
    (γ : ℝ → V) (a d : ℝ)

def integrand (t : ℝ) :=
  coords _ (E.T (P.edge (γ a) (γ t)) (P.form E b (γ t) (deriv γ t)))

def period : E.fiber (P.pt (γ a)) := (coords _).symm (∫ t in a..d, P.integrand E b γ a t)

theorem chain (t : ℝ) (h : P.RegularAt E b (γ t)) (hd : DifferentiableAt ℝ γ t) :
    HasDerivAt (fun s => coords _ (P.potential E b (γ a) (γ s))) (P.integrand E b γ a t) t := by
  obtain ⟨h',e⟩ := P.recenter E b (γ a) _ h
  unfold integrand
  rw [← e,coordinates]
  exact (DifferentiableAt.hasFDerivAt h').comp_hasDerivAt _ hd.hasDerivAt

theorem period_eq (h : ∀ t ∈ Set.uIcc a d, P.RegularAt E b (γ t))
    (hd : ∀ t ∈ Set.uIcc a d, DifferentiableAt ℝ γ t)
    (hi : IntervalIntegrable (P.integrand E b γ a) volume a d) :
    P.period E b γ a d = b.val _ _ (P.edge (γ a) (γ d)) := by
  unfold period
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => P.chain E b γ a t (h t ht) (hd t ht)) hi,P.based,map_zero,sub_zero,
    LinearEquiv.symm_apply_apply]
  rfl

end Plot

namespace Neighborhood

variable (C : Neighborhood A) (E : LocalSystem A.Orb) (b : E.Z)
    (γ : ℝ → C.V) (a d : ℝ) (hb : C.Smooth E b) (h : ContDiff ℝ 1 γ)
    (w : MapsTo γ (Set.uIcc a d) C.U)

include hb h w

theorem integrable : IntervalIntegrable (C.plot.integrand E b γ a) volume a d := by
  have k := ((hb (γ a)).continuousOn_fderiv_of_isOpen C.opens le_rfl).comp
    h.continuous.continuousOn w
  apply ContinuousOn.intervalIntegrable
  refine (k.clm_apply (h.continuous_deriv le_rfl).continuousOn).congr ?_
  intro t ht
  unfold Plot.integrand
  rw [← (C.plot.recenter E b _ _ (hb.regular _ (w ht))).2,coordinates]
  rfl

theorem period_eq : C.plot.period E b γ a d = b.val _ _ (C.plot.edge (γ a) (γ d)) :=
  C.plot.period_eq E b γ a d (fun _ ht => hb.regular _ (w ht))
    (fun t _ => h.differentiable one_ne_zero t) (C.integrable E b γ a d hb h w)

end Neighborhood


end LeanK6.Divisibility.GeneralForms
end
