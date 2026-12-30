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

public import LeanK6.Moduli.Stacks.MetricChoice.Transition
public import LeanK6.Moduli.Stacks.StackMaps.Analytic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7000

namespace LeanK6.Divisibility.Algebraic.Analytic
open CategoryTheory Topology Set Filter Metric
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations
open scoped Classical ContDiff
attribute [local instance] InnerProductSpace.complexToReal

open Uniformization
variable {X : Presentation} {D K : Normal X.atlas}
    (d : Analytic X D) (k : Analytic X K)

include d k in
theorem has_rechart (x : X.atlas.Orb) : Nonempty (D.Rechart K x) := by
  let p := X.atlas.point x
  obtain ⟨u,hu,hz,inv⟩ := k.inverse p
  let ψ (z : D.E) := (X.point (D.coord x z)).val
  have h0 : ψ 0 = (X.point p).val := by
    rw [show ψ 0 = (X.point (D.c p 0)).val from rfl,D.centre]
  have hs : ContDiffAt ℂ ∞ ψ 0 := d.forward p
  have ht := (D.c p).continuous.tendsto 0
  rw [D.centre] at ht
  refine ⟨⟨u ∘ ψ,?_,?_,?_⟩⟩
  · rw [Function.comp_apply,h0,hz]
  · exact ContDiffAt.comp 0 (by rw [h0]; exact hu) hs
  · exact (ht.eventually inv).mono fun _ r => r.symm

def rechart (x : X.atlas.Orb) : D.Rechart K x := (d.has_rechart k x).some

include d k in
theorem compare : D.Analytic K (𝟭 X.atlas.Orb) :=
  Normal.analytic_id_of_rechart (d.has_rechart k)

end LeanK6.Divisibility.Algebraic.Analytic
end

