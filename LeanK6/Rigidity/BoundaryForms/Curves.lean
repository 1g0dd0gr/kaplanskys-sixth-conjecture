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

public import LeanK6.Rigidity.BoundaryForms.Values
public import LeanK6.Rigidity.PeriodForms.Maps

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.Divisibility.Orbifold

namespace LeanK6.Divisibility.RootForms
open Cochain Moduli Elliptic Topology Filter
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal
open ClosedHermitianForm (coords)
open BoundaryRigidity

theorem directional {A : Cover} (s : Model A) {X : Type} [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] {w : A.space → A.space → X} (h : Tangent.Regular s w)
    (p : A.space) {ξ : ℝ → s.K.E} {v : s.K.E} (hξ : HasDerivAt ξ v 0) (h0 : ξ 0 = 0)
    {f : ℝ → X} (he : ∀ᶠ t in 𝓝 (0 : ℝ), f t = w (s.K.c p (ξ t)) p) :
    HasValue f (Tangent.differential s w p v) := by
  intro ℓ
  let L := (ℓ.comp (coords X).symm.toLinearMap).toContinuousLinearMap.restrictScalars ℝ
  have e (x : X) : L (coords X x) = ℓ x := by
    change ℓ ((coords X).symm (coords X x)) = _
    rw [LinearEquiv.symm_apply_apply]
  let g := fun z => coords X (w (s.K.c p z) p)
  have d : HasFDerivAt g (fderiv ℝ g 0) (ξ 0) := by rw [h0]; exact (h.hasDerivative p).hasFDerivAt
  have hd := L.hasFDerivAt.comp_hasDerivAt (0:ℝ) (d.comp_hasDerivAt _ hξ)
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [← e,Tangent.in_coordinates]
  · filter_upwards [he] with t ht
    rw [ht,Function.comp_apply,Function.comp_apply]
    exact (e _).symm

variable {m r : ℕ} [NeZero r] (hm : 2 ≤ m)

def Line (γ : C(ℝ,Labelled m r)) (v : (stack r hm).K.E) : Prop :=
  ∃ ξ : ℝ → (stack r hm).K.E, HasDerivAt ξ v 0 ∧ ξ 0 = 0 ∧
    ∀ᶠ t in 𝓝 (0:ℝ), γ t = (stack r hm).K.c (γ 0) (ξ t)

theorem exists_line (p : Labelled m r) (v : (stack r hm).K.E) :
    ∃ γ : C(ℝ,Labelled m r), γ 0 = p ∧ Line hm γ v := by
  let K := (stack r hm).K
  let ξ : ℝ → K.E := fun t => t • v
  have hd : HasDerivAt ξ v 0 := by simpa [ξ] using (hasDerivAt_id (0:ℝ)).smul_const v
  have h0 : ξ 0 = 0 := zero_smul _ _
  have hc : Continuous ξ := continuous_id.smul continuous_const
  have hsmall : ξ ⁻¹' Metric.ball 0 (K.r p) ∈ 𝓝 0 :=
    hc.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by rw [h0]; exact ClosedHermitianForm.centre_mem p))
  obtain ⟨d,hd',hsub⟩ := Metric.mem_nhds_iff.mp hsmall
  rw [Real.ball_eq_Ioo] at hsub
  have h₁ : -d/2 < 0 := by linarith
  have h₂ : 0 < d/2 := by linarith
  let clip := Set.projIcc (-d/2) (d/2) (h₁.trans h₂).le
  have inc (t : ℝ) : ξ (clip t) ∈ Metric.ball 0 (K.r p) := by
    apply hsub
    exact ⟨lt_of_lt_of_le (by linarith : 0-d < -d/2) (clip t).property.1,
      lt_of_le_of_lt (clip t).property.2 (by linarith : d/2 < 0+d)⟩
  let γ : C(ℝ,Labelled m r) := ⟨fun t => K.c p (ξ (clip t)),
    (K.cont p).comp_continuous (hc.comp (continuous_subtypeVal.comp continuous_projIcc)) inc⟩
  have eq : ∀ᶠ t in 𝓝 (0:ℝ), γ t = K.c p (ξ t) := by
    filter_upwards [Icc_mem_nhds h₁ h₂] with t ht
    change K.c p (ξ (clip t)) = _
    rw [show clip t = ⟨t,ht⟩ from Set.projIcc_of_mem _ ht]
  have he : γ 0 = p := by rw [eq.self_of_nhds,h0,K.centre]
  refine ⟨γ,he,ξ,hd,h0,?_⟩
  rw [he]
  exact eq

def project (γ : C(ℝ,Labelled m r)) : C(ℝ,(rootAtlas m r).Obj) :=
  (Action.chartHomeo (rooted m r)).symm.toContinuousMap.comp ((rootForget m r).comp γ)

def arc (γ : C(ℝ,Labelled m r)) (t : ℝ) : Path (γ 0) (γ t) where
  toFun u := γ (u.val * t)
  continuous_toFun := γ.continuous.comp (continuous_subtypeVal.mul continuous_const)
  source' := by simp
  target' := by simp

theorem projected_segment (γ : C(ℝ,Labelled m r)) (t : ℝ) :
    (rootAtlas m r).segment ⟦Atlas.radial (A := rootAtlas m r) (project γ) t⟧ =
    rootSegment ((Path.Homotopic.Quotient.mk (arc γ t)).map (rootForget m r)) := rfl


end LeanK6.Divisibility.RootForms
end
