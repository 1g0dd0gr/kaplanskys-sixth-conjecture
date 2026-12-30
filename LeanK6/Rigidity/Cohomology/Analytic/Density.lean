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

public import Mathlib.Topology.IsLocalHomeomorph

@[expose] public section

/-!
A local homeomorphism from a Hausdorff space is injective if it has
singleton fibers over the image of a dense set. Two distinct points in
one fiber would give disjoint open neighborhoods whose open images
intersect, and hence a repeated fiber meeting that dense set.
-/

namespace AnalyticPoints

open Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]

theorem injective_on_dense_fibers {f : X → Y} (hf : IsLocalHomeomorph f)
    {S : Set X} (dense : Dense S)
    (single : ∀ x ∈ S, ∀ y, f x = f y → x = y) : Function.Injective f := by
  intro x y e
  by_contra ne
  obtain ⟨U, V, hu, hv, hx, hy, disj⟩ := t2_separation ne
  have op : IsOpen (U ∩ f ⁻¹' (f '' V)) :=
    hu.inter ((hf.isOpenMap _ hv).preimage hf.continuous)
  obtain ⟨z, hz, hzu, w, hw, eq⟩ :=
    dense.exists_mem_open op ⟨x, hx, y, hy, e.symm⟩
  exact Set.disjoint_left.mp disj hzu ((single z hz w eq.symm).symm ▸ hw)

end AnalyticPoints
