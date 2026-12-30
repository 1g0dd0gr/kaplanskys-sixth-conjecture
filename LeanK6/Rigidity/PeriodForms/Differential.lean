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

public import LeanK6.Rigidity.Boundary.Boundary

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 7000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open Cochain Canonical Elliptic Module
open Topology Filter
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal

namespace LeanK6.Divisibility.BoundaryRigidity.Tangent
variable {A B D N : Cover} (s : Model A) (t : Model B)
    {E F : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]

open ClosedHermitianForm (coords)

abbrev RealMap (V W : Type) [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℂ W] :=
  letI := Module.restrictScalars ℝ ℂ W
  V →ₗ[ℝ] W

def differential (w : A.space → A.space → E) (x : A.space) : RealMap s.K.E E :=
  letI := Module.restrictScalars ℝ ℂ E
  letI := IsScalarTower.restrictScalars ℝ ℂ E
  ((coords E).symm.toLinearMap.restrictScalars ℝ).comp
    (fderiv ℝ (fun z => coords E (w (s.K.c x z) x)) 0).toLinearMap

theorem in_coordinates (w : A.space → A.space → E) (x : A.space) (v : s.K.E) :
    coords E (differential s w x v) =
      fderiv ℝ (fun z => coords E (w (s.K.c x z) x)) 0 v :=
  LinearEquiv.apply_symm_apply _ _

def Regular (w : A.space → A.space → E) : Prop :=
  ∃ f : A.space → E, s.K.Smooth (fun x => coords E (f x)) ∧ ∀ x y, w x y = f x - f y

theorem regular (ρ : A.group →* End ℂ E) (ss : Semisimple ρ) (c : H1 ρ) :
    Regular s (s.form ρ c) := by
  have := s.ne
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨f,hf⟩ := s.exists_prim ss z
  obtain ⟨M,hM⟩ := ClosedHermitianForm.exists_flat_semisimple (K:=s.K) E ρ ss _ (coords E)
  exact ⟨f,(hf.canon _ _ M hM (coords E).toLinearMap (moved_apply ρ _)).1.smooth,
    Model.form_eq ss hf⟩

variable {s t}

theorem Regular.hasDerivative {w : A.space → A.space → E} (h : Regular s w) (x : A.space) :
    DifferentiableAt ℝ (fun z => coords E (w (s.K.c x z) x)) 0 := by
  obtain ⟨f,hf,hw⟩ := h
  simp only [hw,map_sub]
  exact ((hf.at x (ClosedHermitianForm.centre_mem x)).differentiableAt (by simp)).sub_const _

theorem Regular.at_eq {w : A.space → A.space → E} {f : A.space → E}
    (hf : s.K.Smooth (fun x => coords E (f x))) (hw : ∀ x y, w x y = f x - f y)
    (x : A.space) (v : s.K.E) :
    coords E (differential s w x v) = fderiv ℝ (fun z => coords E (f (s.K.c x z))) 0 v := by
  rw [in_coordinates]
  have h := ((hf.at x (ClosedHermitianForm.centre_mem x)).differentiableAt (by simp)).hasFDerivAt
  simp only [hw,map_sub]
  rw [(h.sub_const (coords E (f x))).fderiv]

theorem Regular.zero_iff {w : A.space → A.space → E} (h : Regular s w) :
    (∀ x v, differential s w x v = 0) ↔ ∀ x y, w x y = 0 := by
  constructor
  · intro hz x y
    obtain ⟨f,hf,hw⟩ := h
    rw [hw,sub_eq_zero]
    apply (coords E).injective
    refine ClosedHermitianForm.constant hf (fun u => ?_) x y
    ext1 v
    rw [← Regular.at_eq hf hw,hz,map_zero]
    rfl
  · intro hz x v
    apply (coords E).injective
    simp only [in_coordinates,hz,map_zero,fderiv_const_apply]
    rfl

theorem differential_zero (s : Model A) (x : A.space) (v : s.K.E) :
    differential s (0 : A.space → A.space → E) x v = 0 := by
  apply (coords E).injective
  simp only [in_coordinates,Pi.zero_apply,map_zero,fderiv_const_apply]
  rfl

theorem class_zero_of_differential (ρ : A.group →* End ℂ E) (ss : Semisimple ρ) (c : H1 ρ)
    (h : ∀ x v, differential s (s.form ρ c) x v = 0) : c = 0 := by
  have := s.ne
  apply theory.form_injective s ρ ss
  exact ((regular s ρ ss c).zero_iff.mp h)

end LeanK6.Divisibility.BoundaryRigidity.Tangent
end
