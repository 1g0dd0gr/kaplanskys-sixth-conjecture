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

public import LeanK6.TensorNorms.CompatibleBases.Agreement
public import LeanK6.TensorNorms.CompatibleBases.Controlled
public import LeanK6.TensorNorms.CompatibleBases.Entries
public import LeanK6.TensorNorms.CompatibleBases.Finite
public import LeanK6.TensorNorms.CompatibleBases.Ribbon
public import LeanK6.TensorNorms.TensorWords.LocalCase

/-! # Simultaneous additive norms on all words, §5.4 -/
@[expose] public section
noncomputable section
namespace LeanK6.AllWords
open LeanK6.Simple LeanK6.Exhaust LeanK6.GroundField LeanK6.Ultra
open LeanK6.Power.Half LeanK6.Power.Half.Double
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000
set_option maxRecDepth 5000

/-- Finite contraction integrality supplies a single family of norms
on every morphism space, with the trace gap and all ribbon operations. -/
theorem simultaneous : Simultaneous := by
  intro p hp ι fi de t J H rj aj rh ah a ha sa b hb sb h N hn la lb m
  obtain ⟨n,⟨T⟩⟩ := data_of_legal a ha sa la
  obtain ⟨A⟩ := T.model N hn m
  obtain ⟨B⟩ := A.fitted_of_bound h lb (Data.controlled_all A.good A.hN A.weights)
  exact ⟨n,T.L,T.family,B.system A.good A.hN,B.ribbon A.good A.hN⟩

end LeanK6.AllWords
