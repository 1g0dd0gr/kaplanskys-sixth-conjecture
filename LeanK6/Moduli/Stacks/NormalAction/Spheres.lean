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

public import LeanK6.Moduli.Stacks.NormalAction.Atlas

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


open Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable

variable {m : ℕ} (r : ℕ) [NeZero r] (hm : 2 ≤ m)

def labelledSpace : Manifold where
  M := (spheres r).cover m
  metric := stack r hm
  plain _ := inferInstanceAs (Subsingleton Unit)
  rotates := NormalAction.rotates (X:=Labelled m r) (Γ:=Twisted m r) (twisted_moves (r:=r) hm)
  simple := labelled_simply_connected hm

def sphereNormal : Uniformization.Normal (sphereAtlas m r) :=
  (labelledSpace r hm).normal

end LeanK6.Divisibility.NormalAction
end

