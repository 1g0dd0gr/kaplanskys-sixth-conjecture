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
public import LeanK6.Moduli.RootStacks.Metrics.Value

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 9500
set_option synthInstance.maxHeartbeats 135000

namespace LeanK6.Divisibility.RootMetric
open Filter Topology Metric
open scoped Classical ContDiff
attribute [local instance] InnerProductSpace.complexToReal

open LeanK6.PeriodMaps.Spheres LeanK6.PeriodMaps.Harmonic
open Algebraic RootAlgebra Moduli Moduli.RootCurve RootSpace
open CategoryTheory LeanK6.ColoredSpheres.Braid.DiskBraids.Cable

variable {m r : ℕ} [NeZero r] [Fact (2 ≤ m)]

open RootComparison.Etale.Bundled
local notation "M" => presentation m r
local notation "K" => kahler (m:=m) (r:=r) Fact.out
open Presentations NormalAction Orbifold RootComparison
open scoped unitInterval

local notation "U" => Algebraic.Presentation.atlas (presentation m r)
local notation "C₀" => RootSpace.atlas m r
local notation "S" => sphereAtlas m r
local notation "R" => refinement m r
local notation "D" => Fibered.PositiveFormStack.metric (metricStack m r) ()
local notation "N" => sphereNormal r (Fact.out : 2 ≤ m)

local notation "L" => labelledSpace r (Fact.out : 2 ≤ m)
local notation "W" => display m r

variable {E F : LocalSystem (RootSpace.atlas m r).Orb} (P : E.Flat F)
    (s : E.Semisimple) (t : F.Semisimple) (a : E.H) (b : F.H)

theorem detect :
    (∀ x v,
      (D).normal.omega (F.pull (curves m r)) (parts F t) (F.pullH (curves m r) b)
        ((U).vertex x) v =
      P.app ((curves m r).obj ((U).vertex x))
        ((D).normal.omega (E.pull (curves m r)) (parts E s) (E.pullH (curves m r) a)
          ((U).vertex x) v)) ↔
    ∀ u v, intrinsic F b u v = P.app (point u) (intrinsic E a u v) := by
  constructor
  · intro h u v
    obtain ⟨x,⟨p⟩⟩ := reaches u
    obtain ⟨w,e⟩ := all_vectors x (RootSpace.action p v)
    have hw := h x w
    rw [read_form x F t b,read_form x E s a,e,invariant F t b,invariant E s a] at hw
    apply (F.parallel (jump p)).symm.injective
    change F.T (jump p) _ = F.T (jump p) _
    rw [← P.natural]
    have j := congrArg (F.T (atCurve x)) hw
    rw [F.T_parallel,← P.natural,E.T_parallel] at j
    exact j
  · intro h x v
    rw [read_form x F t b,read_form x E s a,h]
    exact P.natural (Groupoid.inv (atCurve x)) _ |>.symm

end LeanK6.Divisibility.RootMetric
end
