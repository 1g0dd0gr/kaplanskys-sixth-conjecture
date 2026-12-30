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

public import LeanK6.Moduli.Stacks.Presentations.Affine
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.IsLocalHomeomorph

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanK6.Divisibility.Algebraic
open Set Filter Topology
open scoped ContDiff

abbrev CoordSpace (n : ℕ) := EuclideanSpace ℂ (Fin n)

structure LocalChart (X : Affine) (n : ℕ) (x : X.C) where
  e : OpenPartialHomeomorph (CoordSpace n) X.C
  source : 0 ∈ e.source
  centre : e 0 = x
  smooth : ContDiffOn ℂ ∞ (fun z => (e z).val) e.source
  coord : (X.I → ℂ) → CoordSpace n
  coord_smooth : ∀ y ∈ e.target, ContDiffAt ℂ ∞ coord y.val
  coord_eq : ∀ y ∈ e.target, e.symm y = coord y.val

namespace LocalChart

variable {X : Affine} {n : ℕ} {x : X.C} (c : LocalChart X n x)

theorem target : x ∈ c.e.target :=
  by simpa only [c.centre] using c.e.map_source c.source

theorem coord_centre : c.coord x.val = 0 := by
  exact (c.coord_eq x c.target).symm.trans ((congrArg c.e.symm c.centre.symm).trans
    (c.e.left_inv c.source))

theorem analytic {z : CoordSpace n} (hz : z ∈ c.e.source) :
    ContDiffAt ℂ ∞ (fun u => (c.e u).val) z :=
  c.smooth.contDiffAt (c.e.open_source.mem_nhds hz)

theorem inverse {z : CoordSpace n} (hz : z ∈ c.e.source) :
    c.coord (c.e z).val = z := by
  rw [← c.coord_eq _ (c.e.map_source hz), c.e.left_inv hz]

theorem recover {p : X.C} (hp : p ∈ c.e.target) :
    c.e (c.coord p.val) = p := by
  rw [← c.coord_eq p hp, c.e.right_inv hp]

end LocalChart

end LeanK6.Divisibility.Algebraic
end
