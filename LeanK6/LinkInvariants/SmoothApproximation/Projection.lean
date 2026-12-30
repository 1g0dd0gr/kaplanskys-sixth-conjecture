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

public import LeanK6.LinkInvariants.SmoothApproximation.Stereo

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.LinkApprox
open Set Function Filter Topology Module
open scoped RealInnerProductSpace

variable {C : Type*}

namespace SphereLink

def Avoids (L : SphereLink C) (S : Stereo) : Prop := ∀ i t, L.curve i t ≠ S.pole

theorem exists_chart [Countable C] (L : SphereLink C) : ∃ S : Stereo, L.Avoids S := by
  obtain ⟨p, hp, h⟩ := L.exists_pole
  exact ⟨Stereo.atPole p hp, fun i t => (h i t).1⟩

theorem Avoids.flip {L : SphereLink C} {S : Stereo} (h : L.Avoids S) : L.Avoids S.flip := h

variable (L : SphereLink C) (S : Stereo) (h : L.Avoids S)

include h in
theorem deriv_forward (i : C) (t : ℝ) :
    deriv (S.forward ∘ L.curve i) t =
      S.push (L.curve i t) (deriv (L.curve i) t) :=
  ((S.hasFDerivAt_forward (L.unit i t) (h i t)).comp_hasDerivAt t
    ((L.smooth i).differentiable one_ne_zero t).hasDerivAt).deriv

def project : C1Link C E3 where
  curve i := S.forward ∘ L.curve i
  periodic i := (L.periodic i).comp S.forward
  smooth i := contDiff_iff_contDiffAt.mpr fun t =>
    (S.smooth_forward (L.unit i t) (h i t)).comp t (L.smooth i).contDiffAt
  immersed i t := by
    rw [L.deriv_forward S h]
    exact S.push_ne_zero (L.unit i t) (h i t) (L.derivative_tangent i t) (L.immersed i t)
  embedded := by
    intro i j s t he
    have ha := congrArg S.back he
    simp only [comp_apply, S.back_forward (L.unit _ _) (h _ _)] at ha
    exact L.embedded _ _ _ _ ha

@[simp] theorem project_curve (i : C) (t : ℝ) :
    (L.project S h).curve i t = S.forward (L.curve i t) := rfl

theorem project_deriv (i : C) (t : ℝ) :
    deriv ((L.project S h).curve i) t = S.push (L.curve i t) (deriv (L.curve i) t) :=
  L.deriv_forward S h i t

@[simp] theorem back_project (i : C) (t : ℝ) :
    S.back ((L.project S h).curve i t) = L.curve i t :=
  S.back_forward (L.unit i t) (h i t)

@[simp] theorem flip_project (i : C) (t : ℝ) :
    (L.project S.flip h.flip).curve i t = -(L.project S h).curve i t := rfl

end SphereLink

namespace SphereFraming

variable {L : SphereLink C} (F : SphereFraming L) (S : Stereo) (h : L.Avoids S)

def project : Framing (L.project S h) where
  vector i t := S.push (L.curve i t) (F.vector i t)
  periodic i := by
    intro t
    simp only [L.periodic i t, F.periodic i t]
  smooth i := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    exact ((S.smooth_push (L.unit i t) (h i t)).comp t (L.smooth i).contDiffAt).clm_apply
      (F.smooth i).contDiffAt
  transverse i t := by
    rw [L.project_deriv]
    exact S.push_transverse (L.unit i t) (h i t) (L.derivative_tangent i t)
      (F.tangent i t) (F.transverse i t)

@[simp] theorem project_vector (i : C) (t : ℝ) :
    (F.project S h).vector i t = S.push (L.curve i t) (F.vector i t) := rfl

theorem pull_project (i : C) (t : ℝ) :
    S.pull ((L.project S h).curve i t) ((F.project S h).vector i t) = F.vector i t :=
  S.pull_push (L.unit i t) (h i t) (F.tangent i t)

theorem flip_project (i : C) (t : ℝ) :
    (F.project S.flip h.flip).vector i t = -(F.project S h).vector i t := by
  rw [project_vector, project_vector, S.push_flip (L.unit i t) (h i t)]
  rfl

def band (i : C) (s a : ℝ) : E4 :=
  S.back (ribbon ((L.project S h).curve i) ((F.project S h).vector i) s a)

@[simp] theorem band_zero (i : C) (s : ℝ) : F.band S h i s 0 = L.curve i s := by
  rw [band, ribbon, zero_smul, add_zero, L.back_project]

theorem band_derivative (i : C) (s : ℝ) :
    HasDerivAt (F.band S h i s) (F.vector i s) 0 := by
  let x := (L.project S h).curve i s
  let w := (F.project S h).vector i s
  have hd : HasDerivAt (fun a : ℝ => x + a • w) w 0 := by
    simpa only [zero_add, one_smul] using
      (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id' (0 : ℝ)).smul_const w)
  have hb := S.hasFDerivAt_back (x + (0 : ℝ) • w)
  have hc := hb.comp_hasDerivAt 0 hd
  rw [zero_smul, add_zero, F.pull_project S h] at hc
  exact hc

end SphereFraming

end LeanK6.Divisibility.LinkApprox
