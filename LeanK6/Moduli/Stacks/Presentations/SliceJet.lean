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

public import LeanK6.Moduli.Stacks.EtaleCharts.CurveImage
public import LeanK6.Moduli.Stacks.ChartMaps.Initial
public import LeanK6.Moduli.Stacks.Presentations.Automorphism

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Morphism
open CategoryTheory Orbifold Uniformization ChartMaps Topology Filter Set
open scoped Classical ContDiff CategoryTheory.Prod
attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxSize 7200
set_option maxHeartbeats 1400000

open Formal

variable {A D Z : Presentation} (f : Morphism A D Z)
    (kA : ClosedHermitianForm A) (kD : ClosedHermitianForm D) (kZ : ClosedHermitianForm Z) (x : A.Obj) (d : D.Obj)

def param : A.V → A.Obj × D.Obj := fun z => (kA.normal.c x z,d)

theorem param_zero : param kA x d 0 = (x,d) :=
  congrArg (·,d) (kA.normal.centre x)

theorem param_diff : DifferentiableAt ℂ
    (fun z => (base A D (param kA x d z)).val) 0 := by
  refine differentiableAt_pi.mpr fun i => ?_
  cases i with
  | inl j => exact (differentiableAt_pi.mp (kA.coord_jet x 0).diff) j
  | inr j =>
    change DifferentiableAt ℂ (fun _ : A.V => (D.point d).val j) 0
    exact differentiableAt_const _

def centreLift (i : A.Obj × D.Obj) : f.W.C := f.sectionAt i ⟨i,f.mem i⟩

theorem centreLift_eq (i : A.Obj × D.Obj) : f.p.map (f.centreLift i) = base A D i :=
  f.section_eq (f.mem i)

def through (z : A.V) : f.W.C :=
  (f.branch (x,d)).e.symm (base A D (param kA x d z))

theorem through_zero : f.through kA x d 0 = f.centreLift (x,d) := by
  rw [through,param_zero]
  rfl

theorem in_domain : ∀ᶠ z in 𝓝 0, param kA x d z ∈ f.U (x,d) := by
  have c : Continuous (param kA x d) := (kA.normal.c x).continuous.prodMk continuous_const
  exact c.continuousAt.eventually ((f.op _).eventually_mem
    (by rw [param_zero]; exact f.mem _))

theorem through_diff : DifferentiableAt ℂ (fun z => (f.through kA x d z).val) 0 := by
  let e := f.branch (x,d)
  let a (z : A.V) := base A D (param kA x d z)
  have mem : a 0 ∈ e.e.target :=
    f.inside (show param kA x d 0 ∈ f.U (x,d) by rw [param_zero]; exact f.mem _)
  have h : DifferentiableAt ℂ (e.g ∘ (fun z => (a z).val)) 0 :=
    ((e.smooth _ mem).differentiableAt (by simp)).comp (f := fun z => (a z).val) 0 (param_diff kA x d)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [f.in_domain kA x d] with z hz
  exact e.eq _ (f.inside hz)

end LeanK6.Divisibility.Algebraic.Morphism
end
