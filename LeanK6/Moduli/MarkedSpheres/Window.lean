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

public import LeanK6.Moduli.MarkedSpheres.Analytic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical
open LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Harmonic.Line
open scoped ContDiff

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

variable [NeZero r] {C : Tree m} {p : Labelled m r}

structure Patch (C : Tree m) (p : Labelled m r) where
  atRoot : Chart C p.proj
  sheet : OpenPartialHomeomorph (Labelled m r) (Stable m r)
  inside : p ∈ sheet.source
  over : ∀ q, sheet q = q.proj

namespace Patch
theorem exists_patch (h : project p.proj = C.coord) : Nonempty (Patch C p) := by
  obtain ⟨c⟩ := chart_exists h
  obtain ⟨e,he,v⟩ := Labelled.isCoveringMap.isLocalHomeomorph p
  exact ⟨⟨c,e,he,fun q => (congrFun v q).symm⟩⟩

theorem exists_at (p : Labelled m r) : Nonempty (Patch (reconstruct p.proj) p) :=
  exists_patch (reconstruct_coord p.proj).symm

variable (P : Patch C p) (hm : 2 ≤ m)

def window : OpenPartialHomeomorph (Labelled m r) C.Data :=
  P.sheet.trans (P.atRoot.analyticChart hm)

theorem window_coord (y : Labelled m r) : P.window hm y = C.coordinates y.proj := by
  change C.coordinates (P.sheet y) = _
  rw [P.over]

theorem at_source : p ∈ (P.window hm).source := by
  refine ⟨P.inside,?_⟩
  change P.sheet p ∈ P.atRoot.U
  rw [P.over]
  exact P.atRoot.center

theorem at_center : P.window hm p = Chart.origin C := by
  rw [P.window_coord hm]
  exact P.atRoot.param_center hm

theorem at_target : Chart.origin C ∈ (P.window hm).target :=
  P.at_center hm ▸ (P.window hm).map_source (P.at_source hm)

theorem at_inverse : (P.window hm).symm (Chart.origin C) = p := by
  rw [← P.at_center hm,(P.window hm).left_inv (P.at_source hm)]

theorem window_vicinity {q : Labelled m r} (h : q ∈ (P.window hm).source) :
    q.proj ∈ C.vicinity := by
  apply P.atRoot.small
  apply P.atRoot.sub
  rw [← P.over q]
  exact h.2

theorem regular {d : C.Data} (h : d ∈ (P.window hm).target) :
    Regular C (fun z => ((P.window hm).symm z).proj) d := by
  have a := (P.window hm).continuousAt_symm h
  refine ⟨P.window_vicinity hm ((P.window hm).map_target h),
    Labelled.isCoveringMap.continuous.continuousAt.comp a,?_⟩
  apply contDiffAt_id.congr_of_eventuallyEq
  filter_upwards [(P.window hm).open_target.mem_nhds h] with z hz
  exact (P.window_coord hm _).symm.trans ((P.window hm).right_inv hz)

end Patch

end LeanK6.Divisibility.Moduli
end
