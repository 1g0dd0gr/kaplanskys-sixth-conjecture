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

public import LeanK6.Moduli.Stacks.NormalAction.Model

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.NormalAction
open CategoryTheory LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations Uniformization
open Set Filter Topology Metric Elliptic
open scoped Classical ContDiff ComplexConjugate RealInnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1200000


namespace Manifold
variable (X : Manifold)

open Uniformization.Presentation

theorem axis_at (p : X.M.space) (z : X.E) :
    X.normal.axis (run X.test p) z =
      mark X.test (X.normal.c (⟨p⟩ : X.Obj) z).val := by
  rw [Uniformization.Normal.axis,X.leg_eq,mark,run,← Functor.map_comp]
  change arrive (X.test.map.map (Point.edge (seed X.test)
    ⟨(X.normal.c (⟨p⟩ : X.Obj) z).val⟩ (1*1))) = _
  rw [one_mul]
  rfl

theorem local_axis (p : X.M.space) :
    ∀ᶠ z in 𝓝 (0:X.E), X.normal.axis (run X.test p) z = identify X.presents (X.K.c p z) := by
  filter_upwards [X.agrees ⟨p⟩] with z hz
  rw [axis_at,hz]
  rfl

theorem holomorphic :
    X.K.Hol (X.normal.kahler (root X.test)) (rebase X.presents).map := by
  intro p
  let q := pick (identify X.presents p)
  have e : X.normal.axis q.path 0 = X.normal.axis (run X.test p) 0 := by
    rw [Uniformization.Normal.axis_zero,Uniformization.Normal.axis_zero]
    exact picked _
  obtain ⟨φ,N,o,m,_,k,d,_,a,_⟩ := X.normal.overlap (X.normal.zero _) (X.normal.zero _) e
  refine ⟨φ,d.contDiffAt (o.mem_nhds m),k,?_⟩
  filter_upwards [X.local_axis p,o.mem_nhds m] with z h hz
  exact h.symm.trans (a z hz)

def compare : X.test.StackLift (X.normal.presentation (root X.test)) (𝟭 X.atlas.Orb) where
  map := rebase X.presents
  hol := X.holomorphic
  square := same_chart X.presents

theorem equal (E : LocalSystem X.atlas.Orb) (s : E.Semisimple) (a : E.H) :
    X.presents.canonical.lift E s a = X.normal.canonical.lift E s a := by
  let U := origins X.atlas
  let H := X.normal.represents (reaches X.presents)
  have m : Decomposition.Realizes (Presents.tests (X.normal.presentation (root X.test)))
      (U.charts X.normal) (𝟭 X.atlas.Orb) :=
    fun _ => ⟨region (root X.test),⟨X.normal.self.realize (U.start (root X.test))⟩⟩
  have d := (Single.decompose H).admissible (U.cover X.normal) (Charted.id _) m
  obtain ⟨w,rfl⟩ := E.class_surjective a
  exact ((X.presents.admissible_map H (Charted.id _) X.compare).pull E s (E.classOf w)).trans
    ((Single.equal H E s (E.classOf w)).trans (d.pull E s (E.classOf w)))

end Manifold

end LeanK6.Divisibility.NormalAction
end

