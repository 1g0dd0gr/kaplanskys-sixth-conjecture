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

public import LeanK6.Moduli.Stacks.Uniformization.Walk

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

def kahler (o : A.Orb) : ClosedHermitianForm (o ⟶ o) (Sheet o) where
  E := D.E
  top := D.top o
  t2 := D.hausdorff o
  conn := by
    let _ := D.top o
    have := D.connected o
    infer_instance
  c u := D.axis (pick u).path
  r u := D.r (A.point (pick u).target)
  a u := D.a (A.point (pick u).target)
  pos _ := D.pos _
  centre u := (D.axis_zero (pick u).path).trans (picked _)
  chart u := D.rotations (pick u).path
  cont _ := D.continuous _
  image _ := D.image _
  smooth _ := D.smooth _
  symm _ := D.symm _
  posdef _ := D.posdef _
  one _ := D.one _
  flat _ := D.flat _
  change := by
    intro u v g x hx y hy e
    rw [D.shift] at e
    obtain ⟨φ,N,op,m,sub,k,d,w,a,l⟩ := D.overlap hx hy e.symm
    exact ⟨φ,N,op,m,sub,k,d,w,fun z hz => (a z hz).trans (D.shift _ _ _).symm,l⟩
  proper := D.proper
  compact := D.cocompact o

def model (o : A.Orb) : Model (universal o) := ⟨D.kahler o,inferInstance⟩

def presentation (o : A.Orb) : Test A.Orb := test (D.model o)

theorem represents (h : Reaches o) : Presents (D.presentation o) := presents (D.model o) h

theorem base_chart (o : A.Orb) (p : Sheet o) (z : D.E) :
    (D.model o).K.c p z = arrive ((pick p).path ≫ D.leg (pick p).target z) := rfl

end Normal

end LeanK6.Divisibility.Uniformization
end

