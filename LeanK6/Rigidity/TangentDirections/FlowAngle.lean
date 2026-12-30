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

public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Calculus.ContDiff.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open Set
open scoped Classical unitInterval ContDiff

namespace FramedMotion
open Topology Filter

namespace PlaneFlow

theorem same_log {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {u v : X → ℂ} (hu : Continuous u) (hv : Continuous v) (x : X)
    (he : u x = v x) (h : ∀ y, Complex.exp (u y) = Complex.exp (v y)) : u = v :=
  Complex.isCoveringMap_exp.eq_of_comp_eq hu hv (funext fun y => Subtype.ext (h y)) x he

theorem log_lift {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] {u : X → ℂ} (hu : Continuous u) (hn : ∀ x, u x ≠ 0)
    (x : X) {z : ℂ} (hz : Complex.exp z = u x) :
    ∃ v : X → ℂ, Continuous v ∧ v x = z ∧ ∀ t, Complex.exp (v t) = u t := by
  obtain ⟨v,⟨e,k⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨u,hu⟩ (a₀ := x) (e₀ := z) hz hn
  exact ⟨v,v.continuous,e,fun t => congrFun k t⟩

structure Orbit (L : ℂ → ℂ) (γ : ℝ → ℂ) : Prop where
  field : Continuous L
  injective : Function.Injective γ
  speed : ∀ t, HasDerivAt γ (Complex.exp (L (γ t))) t

namespace Orbit

variable {L : ℂ → ℂ} {γ : ℝ → ℂ}

def chord (L : ℂ → ℂ) (γ : ℝ → ℂ) (q : ℝ × ℝ) :=
  ∫ t : ℝ in (0:ℝ)..1, Complex.exp (L (γ (q.1 + (q.2 - q.1) * t)))

theorem diagonal (L : ℂ → ℂ) (γ : ℝ → ℂ) (s : ℝ) :
    chord L γ (s,s) = Complex.exp (L (γ s)) := by simp [chord]

variable (h : Orbit L γ)
include h

theorem continuous : Continuous γ := continuous_iff_continuousAt.mpr fun t => (h.speed t).continuousAt

theorem velocity : Continuous (fun t => Complex.exp (L (γ t))) :=
  Complex.continuous_exp.comp (h.field.comp h.continuous)

theorem chord_continuous : Continuous (chord L γ) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact h.velocity.comp ((continuous_fst.comp continuous_fst).add
    (((continuous_snd.comp continuous_fst).sub (continuous_fst.comp continuous_fst)).mul
      continuous_snd))

theorem chord_diff (s t : ℝ) : (t-s) • chord L γ (s,t) = γ t - γ s := by
  have e := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
    (fun a => Complex.exp (L (γ a))) (t-s) s
  rw [mul_zero,add_zero,mul_one,add_sub_cancel] at e
  exact e.trans (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => h.speed x) (h.velocity.intervalIntegrable _ _))

theorem chord_ne (q : ℝ × ℝ) : chord L γ q ≠ 0 := by
  obtain ⟨s,t⟩ := q
  by_cases e : t = s
  · rw [e,diagonal]
    exact Complex.exp_ne_zero _
  intro he
  have d := h.chord_diff s t
  rw [he,smul_zero] at d
  exact e (h.injective (sub_eq_zero.mp d.symm))

theorem angle :
    ∃ A : ℝ × ℝ → ℂ, Continuous A ∧ (∀ s, A (s,s) = L (γ s)) ∧
      ∀ s t : ℝ, (t-s) • Complex.exp (A (s,t)) = γ t - γ s := by
  obtain ⟨A,c,h₀,e⟩ := log_lift h.chord_continuous h.chord_ne (0,0) (diagonal L γ 0).symm
  refine ⟨A,c,?_,fun s t => by rw [e,h.chord_diff]⟩
  exact congrFun (same_log (c.comp (continuous_id.prodMk continuous_id))
    (h.field.comp h.continuous) 0 h₀ (fun s => (e (s,s)).trans (diagonal _ _ _)))

end Orbit

end PlaneFlow

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
