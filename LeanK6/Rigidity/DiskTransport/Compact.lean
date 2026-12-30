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

public import LeanK6.Rigidity.DiskTransport.Collapse

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootForms.Collar

open CategoryTheory Topology Filter
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open Moduli Orbifold
open scoped unitInterval Classical

variable {m r : ℕ} [NeZero r]

variable {Y E : Type*} [TopologicalSpace Y] [CompactSpace Y] [NormedAddCommGroup E]

theorem uniform_radius (P : Y × E → Prop)
    (h : ∀ y, ∀ᶠ p in 𝓝 (y,0), P p) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ y z, ‖z‖ ≤ ρ → P (y,z) := by
  have sub : (Set.univ : Set Y) ×ˢ ({0} : Set E) ⊆ interior {p | P p} := by
    rintro ⟨y,z⟩ ⟨-,hz⟩
    obtain rfl : z = 0 := hz
    exact mem_interior_iff_mem_nhds.mpr (h y)
  obtain ⟨U,V,-,hv,hu,v,H⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    isOpen_interior sub
  obtain ⟨d,hd,k⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds (v (Set.mem_singleton 0)))
  refine ⟨d/2,half_pos hd,fun y z hz => interior_subset (H ⟨hu (Set.mem_univ _),k ?_⟩)⟩
  rw [Metric.mem_ball,dist_zero_right]
  exact lt_of_le_of_lt hz (half_lt_self hd)

theorem uniform_image {X : Type*} [TopologicalSpace X] {U : Set X}
    (f : Y × E → X) (hu : IsOpen U) (hf : ∀ y, ContinuousAt f (y,0))
    (h : ∀ y, f (y,0) ∈ U) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ y z, ‖z‖ ≤ ρ → f (y,z) ∈ U :=
  uniform_radius _ fun y => (hf y).eventually (hu.mem_nhds (h y))

end LeanK6.Divisibility.RootForms.Collar
end
