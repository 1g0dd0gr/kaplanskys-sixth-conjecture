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

public import LeanK6.LinkInvariants.CrossingSequence.Realize

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.SweepRead
open LinkLimit LinkApprox Framing LeanK6.Statements.Links
open Set Filter Topology Function Annulus Annulus.Leg Radial Spatial LinkPosition
open scoped Classical
variable {m n : ℕ} [NeZero n] {g : Equiv.Perm (Fin m)} {b : SpatialBraid.Travel g} {i j : Fin m}
    {s t u r a d ε x y z : ℝ} {C : Type*} {D : Type}
    {es : List (SpatialBraid.Event m)} {e : SpatialBraid.Event m} {A B : Leg m}
    {P : Leg m → ℝ → E3} {v : C → Fin n → E3}
    {p q w : Vertex C n} {Y : SpatialBraid.Event m → ℝ}

open Tokens Braiding SpatialBraid

theorem unstamp (c : C → D) (v : C → Fin n → E3) (ls : List (LinkPosition.Event (Vertex C n))) :
    (ls.filterMap (stamp v c)).map Prod.snd =
      ls.filterMap (record (cycle C n) (yCoord v) (along n c)) := by
  rw [List.map_filterMap]
  simp [stamp,Function.comp_def]

variable {p : List D} {u : Script p p} {P : Leg p.length → ℝ → E3}
    {Y : SpatialBraid.Event p.length → ℝ}

theorem unschedule (u : Script p p) (P : Leg p.length → ℝ → E3)
    (Y : SpatialBraid.Event p.length → ℝ) :
    (schedule P (events (code u)) Y p.get).map Prod.snd = closureWord u := by
  rw [schedule,List.map_append,List.map_append,List.map_reverse,List.map_ofFn,List.map_map,List.map_ofFn]
  rfl

theorem reads_closure [Finite C] {c : C → D} (a : Anchors P v c p.get)
    (h : Profile P (SpatialBraid.scan (code u)) (events (code u)) Y) :
    Slabs.read (v,straight C n) a.fit.polygon.regular a.fit.polygon.count c = Closure.close u.draw := by
  obtain ⟨ls,t⟩ := LinkPosition.scan a.fit.polygon.regular a.fit.polygon.short (zCoord v)
  refine read_as_closure _ _ t ?_
  rw [← unstamp,stamp_eq a h t,unschedule]

end LeanK6.Divisibility.SweepRead
end

