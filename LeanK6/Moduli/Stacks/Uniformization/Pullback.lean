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

public import LeanK6.Moduli.Stacks.Uniformization.Derivative

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Uniformization
open CategoryTheory LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations
open Set Filter Topology Metric
open scoped Classical unitInterval ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1200000
variable {A B C : Orbifold.Atlas} {o x y z : A.Orb} {b : B.Orb}

open Elliptic
open scoped RealInnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

namespace Normal
variable (D : Normal A)

variable {D} {K : Normal B} {F : A.Map B}

namespace Hol
variable (h : D.Hol K F)

def pull (E : LocalSystem B.Orb) (η : K.OneForm E) : D.OneForm (E.pull F.induced) := fun x =>
  letI := Module.restrictScalars ℝ ℂ (E.fiber (F.induced.obj x))
  (η (F.induced.obj x)).comp ((h.tangentMap x).restrictScalars ℝ).toLinearMap

theorem pulls (E : LocalSystem B.Orb) (b : E.Z) (n : Normalized E b)
    (t : K.RegularForm E b) :
    D.differential (E.pull F.induced) (E.pullZ F.induced b) = h.pull E (K.differential E b) := by
  funext x
  have e : D.potential (E.pull F.induced) (E.pullZ F.induced b) x =ᶠ[𝓝 0]
      K.potential E b (F.induced.obj x) ∘ (h.germ x).φ := by
    filter_upwards [h.map x] with z r
    obtain ⟨g,w⟩ := r
    change b.val _ _ (F.induced.map (D.leg x z)) =
      b.val _ _ (K.leg (F.induced.obj x) ((h.germ x).φ z))
    erw [← w,b.property _ _ _ (F.induced.map (D.leg x z)) (B.jump g),n g,map_zero,add_zero]
  apply LinearMap.ext
  intro v
  have r := ((t (F.induced.obj x)).pre (h.zero x) (h.germ x).diff).2 v
  rw [(h.differential x).fderiv] at r
  exact (congrArg (fun u : RealMap D.E (E.fiber (F.induced.obj x)) => u v)
    (derivative_congr e)).trans r

theorem canonical_form (E : LocalSystem B.Orb) (ss : E.Semisimple) (a : E.H) :
    h.pull E (K.omega E ss a) =
      D.omega (E.pull F.induced) (h.analytic.admissible.semisimple E ss) (E.pullH F.induced a) := by
  unfold omega
  rw [h.analytic.admissible.pull E ss a]
  exact (h.pulls E _ (K.normalized E ss a) (K.regular_leg E ss a)).symm

theorem vanishes (E : LocalSystem B.Orb) (ss : E.Semisimple) (a : E.H)
    (z : E.pullH F.induced a = 0) (x : A.Orb) (v : D.E) :
    h.pull E (K.omega E ss a) x v = 0 := by
  rw [h.canonical_form E ss a,z,omega,map_zero]
  exact derivative_const 0 0 v

end Hol

end Normal

end LeanK6.Divisibility.Uniformization
end

