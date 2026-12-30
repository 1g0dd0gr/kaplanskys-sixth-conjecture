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

public import LeanK6.ColoredSpheres.RibbonOperators.Shift

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # The shift is a map of bimodules, by naturality of the braiding -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]
namespace Tails
open LeanK6.PeriodMaps.InvariantIntegral
variable {A : Type*} [Ring A] [Algebra k A]

variable {ρ : J →ₐ[k] Module.End k A} {δ : A →ₐ[k] A} {W U V : Submodule k A}
variable {N a b : ℕ} {f g : Module.End k A} {T : Crossing k J}

theorem Shift.left (F : Shift ρ W N a f) (G : Generated ρ δ W) (hb : Channel.Braided ρ T)
    (n : ℕ) (hn : N ≤ n) (x : A) (hx : x ∈ W ^ n) (y : A) : f (y*x) = y * f x := by
  rw [hb y x,hb y (f x),map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [F.right n hn _ (G.pow n _ _ hx),F.act n hn x hx]

theorem Shift.restrict (F : Shift ρ W N a f) (h : N ≤ b) : Shift ρ W b a f :=
  ⟨fun n hn => F.maps n (h.trans hn), fun n hn => F.onto n (h.trans hn),
    fun n hn => F.kernel n (h.trans hn), fun n hn => F.act n (h.trans hn),
    fun n hn => F.right n (h.trans hn)⟩

end Tails
end LeanK6.ColoredSpheres.Braid


