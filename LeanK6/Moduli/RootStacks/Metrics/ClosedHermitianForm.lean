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
public import LeanK6.Moduli.RootStacks.Metrics.Action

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
local notation "c" => coordinatesAt m r

variable (p : (Bundle.objects m r).C) {x : CoordSpace (m-2)}

open Algebraic.Presentation

theorem moves (q : (Bundle.objects m r).C) (u : (Bundle.arrows m r).C)
    {y : CoordSpace (m-2)} (hx : x ∈ (c p).e.source) (hy : y ∈ (c q).e.source)
    (hs : (M).s.map u = (c p).e x) (ht : (M).t.map u = (c q).e y) :
    ∃ t : Twisted m r, ∀ᶠ z in 𝓝 y, (localLift q hy).label z =
      t • (localLift p hx).label (Presentation.move (c) p q u z) := by
  have inside := through (c) hx hy hs ht
  let f := Presentation.move (c) p q u
  have hf : Tendsto f (𝓝 y) (𝓝 x) := by
    rw [← move_point (c) hx hs ht]
    exact inside.hol.continuousAt
  let v : CoordSpace (m-2) → Arrows m r :=
    fun z => arrow ((M).sectionAt u ((c q).e z))
  obtain ⟨t,ht'⟩ := branches (x:=y) (v:=v) (a:=branch p x ∘ f) (b:=branch q y) (by
    filter_upwards [inside.nearby,hf.eventually (on_branch p hx),on_branch q hy]
      with z hz ha hb
    change Inside (c) p q u z at hz
    have H := hz.section_continuous
    exact ⟨ha.1.comp hz.hol.continuousAt,hb.1,arrow_cont.continuousAt.comp H,
      (arrow_src _).trans ((congrArg (chartBase m r) hz.read_move.symm).trans ha.2.symm),
      (arrow_tgt _).trans ((congrArg (chartBase m r) hz.hits).trans hb.2.symm)⟩)
  refine ⟨t,?_⟩
  filter_upwards [ht',hf.eventually (agrees p hx),agrees q hy] with z h₁ h₂ h₃
  change _ = t • (localLift p hx).label (f z)
  rw [h₂,h₃]
  exact h₁

def atlas (m r : ℕ) [NeZero r] [Fact (2 ≤ m)] :
    Atlas (kahler (m:=m) (r:=r) Fact.out) (presentation m r) where
  «c» := coordinatesAt m r
  inj := labels_injective m r
  L p _ h := localLift p h
  near p _ := near p
  move p q u _ _ := moves p q u

def metricStack (m r : ℕ) [NeZero r] [Fact (2 ≤ m)] : Fibered.PositiveFormStack.{1,1} where
  toSmoothProperEtaleStack := algebraicStack m r
  connected _ := algebraicConnected m r
  metric _ := (atlas m r).kahler

end LeanK6.Divisibility.RootMetric
end
