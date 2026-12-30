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

public import LeanK6.Rigidity.Pentagon.Ray

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootForms.Refinement.Inward

open CategoryTheory Topology Filter
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open Moduli Moduli.RootCurve
open scoped unitInterval Classical

variable {m r : ℕ} [NeZero r]

open Orbifold

variable [Fact (2 ≤ m)] {x : Labelled m r}

def toBoundary (hx : x.proj ∈ chamber m r) (h : Spheres.lifted x.proj = x) :
    rootPoint (labels m r 1).proj ⟶ rootPoint x.proj :=
  let δ := (ray_exists x hx h).choose
  let g : SmoothRay δ := (ray_exists x hx h).choose_spec.1
  approach δ.symm (labels_on_chamber m r 1) (around _) (around _) (g.through (around _))

theorem toBoundary_unique (hx : x.proj ∈ chamber m r) (h : Spheres.lifted x.proj = x)
    (δ : Path x (labels m r 1)) (g : SmoothRay δ)
    {C : Moduli.Tree m} (a : x.proj ∈ C.vicinity) :
    toBoundary hx h =
      approach δ.symm (labels_on_chamber m r 1) (around _) a (g.through a) :=
  (ray_exists x hx h).choose_spec.1.unique g _ _ _

theorem toBoundary_label (hx : x.proj ∈ chamber m r) (h : Spheres.lifted x.proj = x) :
    root_paths (Fact.out : 2 ≤ m) (labels m r 1) x (toBoundary hx h) = 1 := by
  unfold toBoundary
  dsimp only
  rw [approach_eq,root_segment_one]

end LeanK6.Divisibility.RootForms.Refinement.Inward
end
