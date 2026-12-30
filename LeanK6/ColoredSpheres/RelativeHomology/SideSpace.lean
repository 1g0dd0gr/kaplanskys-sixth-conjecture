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

public import LeanK6.ColoredSpheres.RelativeHomology.EvaluationSpace
public import LeanK6.ColoredSpheres.RelativeHomology.Corners

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! The simultaneous edge conditions for a five-point primitive can
be checked on generators, without choosing common germs for an
infinite family of tensors. -/
noncomputable section
open Module TensorProduct
namespace LeanK6.PeriodMaps.Unpack
open Atlas Pentagon
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 3500
universe u v w
variable {k : Type u} [Field k]
  {B : Type v} [Ring B] [Algebra k B] {Ω : Type w}
  (D : Form unitInterval (Payload k B 3 →ₗ[k] k) Ω)
  (G : Form Point (Payload k B 4 →ₗ[k] k) Point)

def rim : Submodule k (Payload k B 4) :=
  matchesOn D G (face k B 3 0) LinearMap.id (parameter 0) ea ⊓
  (matchesOn D G (face k B 3 1) LinearMap.id (parameter 1) ab ⊓
  (matchesOn D G (face k B 3 2) LinearMap.id (parameter 2) bc ⊓
  (matchesOn D G (face k B 3 3) LinearMap.id (parameter 3) cd ⊓
   matchesOn D G (lastFace k B 3) LinearMap.id (parameter 4) de)))

theorem rim_sides {w : Payload k B 4} (h : w ∈ rim D G) : Sides D w := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨G.post (value k w),h₀,h₁,h₂,h₃,h₄⟩

end LeanK6.PeriodMaps.Unpack

