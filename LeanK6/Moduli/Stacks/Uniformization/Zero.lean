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

public import LeanK6.Moduli.Stacks.Uniformization.Recenter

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

variable (E : LocalSystem A.Orb) (b : E.Z)

theorem detects (n : Normalized E b) (h : D.RegularForm E b) :
    (∀ x v, D.differential E b x v = 0) ↔ b = 0 := by
  constructor
  · intro zero
    apply local_to_global E b _ n
    intro p
    refine ⟨D.disc p,(D.image_coord p _ Subset.rfl isOpen_ball).mem_nhds
      ⟨0,mem_ball_self (D.pos _),D.centre p⟩,?_⟩
    intro q f hf
    have m : q ∈ D.disc p := f.target ▸ hf 1
    obtain ⟨z,k,rfl⟩ := m
    have v := potential_zero_on E b (chart (A:=A) (D.c p)) isOpen_ball
      (convex_ball (0:D.E) (D.r p)) (fun _ m => (D.chart_value E b n h p m).1)
      (by
        intro y m u
        obtain ⟨t,e⟩ := (D.chart_value E b n h p m).2
        exact (e u).trans (zero _ _))
      (mem_ball_self (D.pos _)) k
    rw [D.local_segment k f hf,leg]
    erw [b.property,n (D.ref (A.vertex p)),zero_add]
    exact (congrArg (E.T (A.jump (D.ref (A.vertex p)))) v).trans (map_zero _)
  rintro rfl x v
  exact derivative_const 0 _ _

theorem omega_zero (s : E.Semisimple) (a : E.H) :
    (∀ x v, D.omega E s a x v = 0) ↔ a = 0 := by
  rw [omega,D.detects _ _ (D.normalized E s a) (D.regular_leg E s a)]
  constructor
  · intro e
    rw [← D.canonical.represents E s a,e,map_zero]
  · rintro rfl
    exact map_zero _

theorem pull_zero {K : Normal B} {F : A.Map B} (f : D.Hol K F)
    (L : LocalSystem B.Orb) (s : L.Semisimple) (a : L.H) :
    (∀ x v, f.pull L (K.omega L s a) x v = 0) ↔ L.pullH F.induced a = 0 := by
  rw [f.canonical_form,D.omega_zero]

end Normal

end LeanK6.Divisibility.Uniformization
end

