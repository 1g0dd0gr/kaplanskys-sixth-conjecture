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

public import LeanK6.Moduli.Stacks.Orbifolds.Directions
public import LeanK6.Moduli.Stacks.Orbifolds.Loops
public import LeanK6.Rigidity.HarmonicForms.Canonical
public import LeanK6.Rigidity.HarmonicForms.Integral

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
abbrev RealMap (V W : Type) [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℂ W] :=
  letI := Module.restrictScalars ℝ ℂ W
  V →ₗ[ℝ] W

variable {V W U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U]
variable {E L : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup L] [Module ℂ L] [FiniteDimensional ℂ L]

def Regular (f : V → E) (x : V) : Prop :=
  DifferentiableAt ℝ (fun y => coords E (f y)) x

def derivative (f : V → E) (x : V) : RealMap V E :=
  letI := Module.restrictScalars ℝ ℂ E
  letI := IsScalarTower.restrictScalars ℝ ℂ E
  ((coords E).symm.toLinearMap.restrictScalars ℝ).comp
    (fderiv ℝ (fun y => coords E (f y)) x).toLinearMap

theorem coordinates (f : V → E) (x v : V) :
    coords E (derivative f x v) = fderiv ℝ (fun y => coords E (f y)) x v :=
  LinearEquiv.apply_symm_apply _ _

theorem regular_zero (x : V) : Regular (fun _ : V => (0 : E)) x := differentiableAt_const _

theorem derivative_const (e : E) (x v : V) : derivative (fun _ => e) x v = 0 := by
  apply (coords E).injective
  rw [coordinates,fderiv_const_apply,map_zero]
  rfl

theorem derivative_congr {f g : V → E} {x : V} (h : f =ᶠ[𝓝 x] g) :
    derivative f x = derivative g x := by
  have e : (fun y => coords E (f y)) =ᶠ[𝓝 x] fun y => coords E (g y) := h.fun_comp _
  unfold derivative
  rw [e.fderiv_eq]

namespace Regular

variable {f : V → E} {x : V} (h : Regular f x)
include h

theorem congr {g : V → E} (e : g =ᶠ[𝓝 x] f) : Regular g x :=
  DifferentiableAt.congr_of_eventuallyEq h (e.fun_comp (coords E))

theorem post (P : E →ₗ[ℂ] L) (a : L) {g : V → L} (e : ∀ᶠ y in 𝓝 x, g y = a + P (f y)) :
    Regular g x ∧ ∀ v, derivative g x v = P (derivative f x v) := by
  let B := ((coords L).toLinearMap.comp (P.comp (coords E).symm.toLinearMap)).toContinuousLinearMap
  let R := B.restrictScalars ℝ
  have eq (t : E) : R (coords E t) = coords L (P t) := by
    change coords L (P ((coords E).symm (coords E t))) = _
    rw [LinearEquiv.symm_apply_apply]
  let G := fun y => coords E (f y)
  have w : (fun y => coords L (g y)) =ᶠ[𝓝 x] fun y => coords L a + R (G y) := by
    filter_upwards [e] with y hy
    rw [hy,map_add,← eq]
  have hg : DifferentiableAt ℝ G x := h
  have hd := (R.hasFDerivAt.comp x hg.hasFDerivAt).const_add (coords L a)
  refine ⟨hd.differentiableAt.congr_of_eventuallyEq w,fun v => ?_⟩
  apply (coords L).injective
  rw [coordinates,← eq,coordinates,w.fderiv_eq]
  exact DFunLike.congr_fun hd.fderiv v

theorem map (P : E →ₗ[ℂ] L) {g : V → L} (e : ∀ᶠ y in 𝓝 x, g y = P (f y)) :
    Regular g x ∧ ∀ v, derivative g x v = P (derivative f x v) :=
  h.post P 0 (by simpa only [zero_add] using e)

theorem pre {φ : W → V} {y : W} (hy : φ y = x) (hd : DifferentiableAt ℝ φ y) :
    Regular (f ∘ φ) y ∧ ∀ v, derivative (f ∘ φ) y v = derivative f x (fderiv ℝ φ y v) := by
  subst x
  have hf : DifferentiableAt ℝ (fun t => coords E (f t)) (φ y) := h
  have hg := hf.hasFDerivAt.comp y hd.hasFDerivAt
  refine ⟨hg.differentiableAt,fun v => ?_⟩
  apply (coords E).injective
  rw [coordinates,coordinates]
  exact DFunLike.congr_fun hg.fderiv v

theorem value {γ : ℝ → V} {v : V} (hc : γ 0 = x) (hd : HasDerivAt γ v 0) :
    HasValue (f ∘ γ) (derivative f x v) := by
  subst x
  intro ℓ
  let R := (ℓ.comp (coords E).symm.toLinearMap).toContinuousLinearMap.restrictScalars ℝ
  have eq (e : E) : R (coords E e) = ℓ e := by
    change ℓ ((coords E).symm (coords E e)) = _
    rw [LinearEquiv.symm_apply_apply]
  have hf : DifferentiableAt ℝ (fun t => coords E (f t)) (γ 0) := h
  simp only [Function.comp_apply,← eq,coordinates]
  exact R.hasFDerivAt.comp_hasDerivAt _ (hf.hasFDerivAt.comp_hasDerivAt 0 hd)

end Regular

end LeanK6.Divisibility.GeneralForms
end
