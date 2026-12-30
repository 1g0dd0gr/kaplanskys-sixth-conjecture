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

public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section
set_option autoImplicit false

namespace HarmonicMaps
open Set Filter Topology

/-- A finite set of positive bounds has a common one. -/
theorem common_bound {ι : Type} [Finite ι] {f : ι → ℝ} (h : ∀ i, 0 < f i) : ∃ s, 0 < s ∧ ∀ i, s ≤ f i := by
  have ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i, s < f i := eventually_all.mpr fun i =>
    nhdsWithin_le_nhds (Iio_mem_nhds (h i))
  obtain ⟨s, hs, s0⟩ := (ev.and self_mem_nhdsWithin).exists
  exact ⟨s, s0, fun i => (hs i).le⟩

end HarmonicMaps
