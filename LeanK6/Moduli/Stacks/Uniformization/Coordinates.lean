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

public import LeanK6.Moduli.Stacks.Uniformization.Metric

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

theorem coordinate (p : o ⟶ x) {z : D.E} (hz : z ∈ D.domain x) :
    Nonempty (ChartLift A (D.presentation o) (D.coord x) z) := by
  let u := D.axis p z
  let q := pick u
  have e : D.axis q.path 0 = D.axis p z := (D.axis_zero _).trans (picked u)
  obtain ⟨φ,N,op,m,_,k,d,_,a,_⟩ := D.overlap (D.zero _) hz e
  obtain ⟨g,hg⟩ := (same_iff (p ≫ D.leg x z) q.path).mp (picked u).symm
  refine ⟨⟨⟨u⟩,φ,k,?_,g,?_⟩⟩
  · exact ((d.contDiffAt (op.mem_nhds m)).differentiableAt (by simp)).restrictScalars ℝ
  filter_upwards [op.mem_nhds m] with t ht
  let r := pick (D.axis q.path (φ t))
  obtain ⟨f,hf⟩ := (same_iff (p ≫ D.leg x t) r.path).mp
    ((a t ht).trans (picked _).symm)
  refine ⟨f,?_⟩
  change (chart (A:=A) (D.coord x)).edge z t ≫ A.jump f =
    A.jump g ≫ inv q.path ≫ 𝟙 o ≫ r.path
  apply (cancel_epi (p ≫ D.leg x z)).mp
  erw [← Category.assoc,Category.assoc p,D.leg_add,hf,
    ← Category.assoc,hg,Category.id_comp,IsIso.hom_inv_id_assoc]

theorem coordinates (p : A.Obj) (t : o ⟶ A.vertex p) :
    Nonempty (ChartLift A (D.presentation o) (D.c p) 0) :=
  D.coordinate t (D.zero _)

end Normal

end LeanK6.Divisibility.Uniformization
end

