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

public import LeanK6.Moduli.Stacks.Presentations.Action
public import LeanK6.Moduli.Stacks.Presentations.Replace
public import LeanK6.Moduli.Stacks.Linearization.Main
public import LeanK6.Moduli.Stacks.Linearization.Normalize

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Presentation
open CategoryTheory Topology Set Filter Metric
open scoped ContDiff Classical

variable (X : Presentation)

structure LinearCharts where
  c : X.Charts
  a : X.Tensor
  compatible : Compatible c a
  normal : ∀ p, Linearization.Normal (a p)
  ρ : ∀ p, X.Stab p →* (X.V ≃ₗᵢ[ℂ] X.V)
  linear : ∀ p g, ∀ᶠ z in 𝓝 (0 : X.V), move c p p g.val z = ρ p g z

variable {X}

def align (c : X.Charts) (a : X.Tensor) (h : Compatible c a)
    (n : ∀ p, Linearization.Normal (a p)) : X.LinearCharts :=
  let B := fun p => (action c p).linearize (n p) (preserves c p h)
  { c := replace c (fun p => (B p).toChart)
    a := update (fun p => (B p).toChart)
    compatible := compatible_replace c _ h
    normal := fun p => (B p).normal
    ρ := fun p => (B p).ρ
    linear := by
      intro p g
      have t := (B p).backward_hol.continuousAt.tendsto
      rw [(B p).backward_zero] at t
      filter_upwards [t.eventually ((B p).action g),(B p).right] with z hz e
      exact hz.trans (congrArg ((B p).ρ g) e) }

def linearCharts (c : X.Charts) (a : X.Tensor) (h : Invariant c a)
    (n : ∀ p, Linearization.ClosedHermitianForm (a p)) : X.LinearCharts :=
  let B := fun p => (n p).normalize
  align (replace c B) (update B) (compatible_replace c B ((invariant_iff c a).mp h))
    (fun p => (B p).normal)

end LeanK6.Divisibility.Algebraic.Presentation
end
