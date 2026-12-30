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

public import LeanK6.Rigidity.DualGraphs.GraphSmoothing
public import LeanK6.Moduli.MarkedSpheres.Derivatives

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 190000

namespace LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData
open Filter Set Metric Topology
open scoped Classical OnePoint BigOperators Topology
open LeanK6.Divisibility Moduli
variable {J : Type} [Fintype J] {z : J → ℂ → ℂ} {T : ExpansionData z} {m : ℕ}

namespace PoleChart
variable (R : PoleChart T m) {B C P : T.Component} {i j k : Fin m} {a b d : J}

def markingCoord (a : J) (t x : ℂ) :=
  if x = z R.pole t then 0 else
    Moduli.Distance.localCoord (R.e.symm a) (R.basis a) (R.affine t) ((x - z R.pole t)⁻¹)

def basisLength (a : J) (t : ℂ) := (R.basis a).width (R.affine t)

theorem length_ne (a : J) {t : ℂ} (q : Regular T t) : R.basisLength a t ≠ 0 :=
  sub_ne_zero.mpr ((R.affine_injective q).ne (R.basis a).ne.symm)

theorem pole_formula (t x : ℂ) :
    R.markingCoord R.pole t x = R.basisLength R.pole t * (x - z R.pole t) /
      (1 - R.affine t (R.basis R.pole).a * (x - z R.pole t)) := by
  rw [markingCoord]
  by_cases n : x = z R.pole t
  · simp [n]
  rw [ite_eq_right n,show R.e.symm R.pole = none from Equiv.symm_apply_apply _ _,
    Moduli.Distance.localCoord,Option.elim_none,basisLength]
  have e (d w : ℂ) (h : d ≠ 0) : d⁻¹ - w = (1-w*d)/d := by field_simp
  rw [e _ _ (sub_ne_zero.mpr n),div_div_eq_mul_div]

variable (v : J → ℂ → ℂ)

def tangent (a : J) (t : ℂ) :=
  deriv (fun u : ℂ => R.markingCoord a t (z a t + u * v a t)) 0

theorem tangent_pole (t : ℂ) : R.tangent v R.pole t = R.basisLength R.pole t * v R.pole t := by
  have h := (hasDerivAt_id' (0 : ℂ)).mul_const (v R.pole t)
  have d := (h.const_mul (R.basisLength R.pole t)).div
    ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub
      (h.const_mul (R.affine t (R.basis R.pole).a))) (by simp)
  simp only [Pi.sub_apply,zero_mul,mul_zero,sub_zero,one_pow,one_mul,mul_one,div_one] at d
  rw [tangent]
  simp only [R.pole_formula,add_sub_cancel_left]
  exact d.deriv

theorem tangent_label {t : ℂ} (q : Regular T t) (i : Fin m) :
    R.tangent v (R.label i) t =
      (-v (R.label i) t / (z (R.label i) t - z R.pole t)^2) / R.basisLength (R.label i) t := by
  let x := fun u : ℂ => z (R.label i) t + u * v (R.label i) t
  have h : HasDerivAt x (v (R.label i) t) 0 := by
    simpa only [one_mul] using!
      (((hasDerivAt_id' (0 : ℂ)).mul_const (v (R.label i) t)).const_add (z (R.label i) t))
  have n : x 0 ≠ z R.pole t := by
    simpa [x] using! q.inj.ne (R.label_ne_pole i)
  have d := ((((h.sub_const (z R.pole t)).inv (sub_ne_zero.mpr n)).sub_const
    (R.affine t i)).div_const (R.basisLength (R.label i) t))
  rw [show x 0 = z (R.label i) t by simp [x]] at d
  rw [tangent]
  apply HasDerivAt.deriv
  apply d.congr_of_eventuallyEq
  filter_upwards [h.continuousAt.eventually_ne n] with u hn
  change R.markingCoord (R.label i) t (x u) = _
  rw [markingCoord,ite_eq_right hn,
    show R.e.symm (R.label i) = some i from Equiv.symm_apply_apply _ _]
  rfl

theorem tangent_finite {t : ℂ} (q : Regular T t) (n : a ≠ R.pole) :
    R.tangent v a t = (-v a t / (z a t - z R.pole t)^2) / R.basisLength a t := by
  obtain ⟨i,rfl⟩ := R.label_of_ne n
  exact R.tangent_label v q i

end PoleChart

end LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData
end
