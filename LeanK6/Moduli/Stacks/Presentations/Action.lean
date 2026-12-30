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

public import LeanK6.Moduli.Stacks.Presentations.Coordinates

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

variable {X} (c : X.Charts) (p : X.U.C)

theorem around (g : X.Stab p) : ∀ᶠ y in 𝓝 (0 : X.V), Inside c p p g.val y :=
  (through c (c p).source (c p).source
    (g.left.trans (c p).centre.symm) (g.right.trans (c p).centre.symm)).nearby

theorem param_tendsto : Tendsto (c p).e (𝓝 0) (𝓝 p) := by
  simpa only [(c p).centre] using ((c p).e.continuousAt (c p).source).tendsto

def action : Linearization.Germ (X.Stab p) X.V where
  φ g := move c p p g.val
  fixed g := move_point c (c p).source
    (g.left.trans (c p).centre.symm) (g.right.trans (c p).centre.symm)
  hol_near g := (around c p g).mono fun _ h => h.hol
  unit := by
    filter_upwards [(param_tendsto c p).eventually (X.identity_near p),
      (c p).e.open_source.mem_nhds (c p).source] with z hz h
    change (c p).coord (X.localAction (X.identity p) ((c p).e z)).val = z
    rw [hz]
    exact (c p).inverse h
  mul g h := by
    have e := X.compose_near g.val h.val (g.right.trans h.left.symm)
    rw [h.right] at e
    filter_upwards [(param_tendsto c p).eventually e,around c p h] with z hz k
    change (c p).coord (X.localAction (X.transport g.val h.val (g.right.trans h.left.symm)) ((c p).e z)).val = _
    rw [hz,← k.read_move]
    rfl

theorem preserves {a : X.Tensor} (h : Compatible c a) :
    (action c p).Preserves (a p) :=
  fun g => (around c p g).mono fun z hz => h _ _ _ z hz

end LeanK6.Divisibility.Algebraic.Presentation
end
