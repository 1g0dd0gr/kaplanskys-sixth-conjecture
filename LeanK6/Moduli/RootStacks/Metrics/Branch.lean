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
public import LeanK6.Moduli.RootStacks.Metrics.Local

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
open CategoryTheory

variable {m r : ℕ} [NeZero r] [Fact (2 ≤ m)]

open RootComparison.Etale.Bundled
local notation "M" => presentation m r
local notation "K" => kahler (m:=m) (r:=r) Fact.out
local notation "c" => coordinatesAt m r

variable (p : (Bundle.objects m r).C) {x : CoordSpace (m-2)}

def branch (x : CoordSpace (m-2)) : CoordSpace (m-2) → Room m r :=
  Room.left.s (underlying p x) ∘ underlying p

theorem on_branch (h : x ∈ (c p).e.source) :
    ∀ᶠ z in 𝓝 x, ContinuousAt (branch p x) z ∧ (branch p x z).base = underlying p z := by
  let S := Room.left (m:=m) (r:=r)
  filter_upwards [(c p).e.open_source.mem_nhds h,
    underlying_continuous p h ((S.op _).mem_nhds (S.mem _))] with z hz hx
  exact ⟨((S.cont _).continuousAt ((S.op _).mem_nhds hx)).comp
    (underlying_continuous p hz), S.proj _ _ hx⟩

def firstLabel (x : CoordSpace (m-2)) := Room.label ∘ branch p x

theorem first_continuous (h : x ∈ (c p).e.source) : ContinuousAt (firstLabel p x) x :=
  Room.cont_label.continuousAt.comp (on_branch p h).self_of_nhds.1

def localLift (h : x ∈ (c p).e.source) : Lift (K) (M) x where
  center := firstLabel p x x
  φ := ((immersed Fact.out).normal (firstLabel p x x)).ε ∘ firstLabel p x
  zero := ((immersed Fact.out).normal (firstLabel p x x)).zero
  hol := (lifted_derivative p h (on_branch p h).self_of_nhds.1
    ((on_branch p h).mono fun _ v => v.2)).hol.of_le le_top
  immersion := (lifted_derivative p h (on_branch p h).self_of_nhds.1
    ((on_branch p h).mono fun _ v => v.2)).inj

theorem agrees (h : x ∈ (c p).e.source) :
    ∀ᶠ z in 𝓝 x, (localLift p h).label z = (branch p x z).label := by
  let N := (immersed Fact.out).normal (firstLabel p x x)
  filter_upwards [first_continuous p h (N.ε.open_source.mem_nhds N.src)] with z hz
  exact N.ε.left_inv hz

theorem labels_injective (m r : ℕ) [NeZero r] [Fact (2 ≤ m)] :
    ChartsInjective (kahler (m:=m) (r:=r) Fact.out) := by
  intro y a ha b hb eq
  let N := (immersed Fact.out).normal y
  exact N.ε.symm.injOn (N.sub ha) (N.sub hb) eq

end LeanK6.Divisibility.RootMetric
end
