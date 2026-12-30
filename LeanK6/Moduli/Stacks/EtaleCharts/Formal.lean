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

public import LeanK6.Moduli.Stacks.EtaleCharts.FormalLift
public import LeanK6.Moduli.Stacks.EtaleCharts.FormalDual
public import Mathlib.RingTheory.RingHom.Etale

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 3200

namespace LeanK6.Divisibility.Algebraic

open LeanK6.Divisibility.Algebraic.Affine Formal

variable {X Y : Affine}

namespace Regular

variable (f : Regular X Y) (x : X.C) {v : X.I → ℂ}

theorem velocity_app (z : X.Pt (DualNumber ℂ)) :
    velocity (f.app z) = f.jacobian (push π z).val (velocity z) := by
  funext i
  exact congrArg TrivSqZeroExt.snd (polynomial (f.pol i) (push π z).val (velocity z))

theorem jacobian_tangent (hv : v ∈ X.tangent x) :
    f.jacobian x.val v ∈ Y.tangent (f.map x) := by
  have h := velocity_mem (f.app (jet x hv))
  rw [f.velocity_app,velocity_jet,f.push_app,jet_base] at h
  exact h

theorem app_jet (hv : v ∈ X.tangent x) :
    f.app (jet x hv) = jet (f.map x) (f.jacobian_tangent x hv) := by
  apply Subtype.ext
  funext i
  exact polynomial (f.pol i) x.val v

end Regular

theorem Etale.of_formallyEtale (f : Regular X Y) (hf : f.pullCoord.toRingHom.FormallyEtale) :
    Etale f := by
  intro x
  have lifting (w : Y.I → ℂ) (hw : w ∈ Y.tangent (f.map x)) :
      ∃! z : X.Pt (DualNumber ℂ), f.app z = jet (f.map x) hw ∧ push π z = x :=
    f.existsUnique_lift hf π surjective nilpotent x _ (jet_base _ hw)
  refine ⟨fun _ hv => f.jacobian_tangent x hv,?_,?_⟩
  · intro v hv w hw e
    obtain ⟨z,_,h⟩ := lifting _ (f.jacobian_tangent x hv)
    have h₁ := h (jet x hv) ⟨f.app_jet x hv,jet_base x hv⟩
    have h₂ := h (jet x hw) ⟨(f.app_jet x hw).trans (Subtype.ext
      (congrArg (dual (f.map x).val) e.symm)),jet_base x hw⟩
    exact congrArg velocity (h₁.trans h₂.symm)
  · intro w hw
    obtain ⟨z,⟨hz,hx⟩,_⟩ := lifting w hw
    refine ⟨velocity z,velocity_mem_of x z hx,?_⟩
    have e := f.velocity_app z
    rw [hx,hz,velocity_jet] at e
    exact e.symm

theorem Etale.of_ringHomEtale (f : Regular X Y) (hf : f.pullCoord.toRingHom.Etale) :
    Etale f := by
  let := f.pullCoord.toRingHom.toAlgebra
  have : Algebra.Etale Y.Coord X.Coord := hf
  exact Etale.of_formallyEtale f (Algebra.Etale.formallyEtale (R := Y.Coord) (A := X.Coord))

end LeanK6.Divisibility.Algebraic
end
