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

public import LeanK6.Rigidity.MotionOfMarks.MotionLevels

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6900

namespace LeanK6.PeriodMaps.Sphere.Geo
open Filter Set Metric Topology
open scoped Classical OnePoint BigOperators Topology unitInterval
open LeanK6.PeriodMaps.Atlas PathClasses
open LeanK6.ColoredSpheres.Braid DiskBraids
open ColoredDisk ColoredDisk.FramedLifts
open Rotate Cluster

namespace Cluster.ExpansionData
variable {J : Type} [Fintype J] {z : J → ℂ → ℂ} (T : ExpansionData z)

def enclosing (i : J) := T.supported.filter (fun k => i ∈ k.2)

variable {T} (gl : SphericalChart.StableWitness.Gluing T)
  (A : 3 ≤ (Finset.univ.image (fun i => T.coeff i 0)).card)

include gl

theorem enclosing_depth (i : J) : (T.enclosing i).card = T.terminalDepth A i := by
  let D := T.terminal A i
  have e := T.terminal_parent A i
  have hi := T.mem_terminal A i
  have hD : T.Active D := e.active
  have hb : T.branch (T.terminalDepth A i + 1) i = {i} := e.branch_eq (Finset.mem_singleton_self _)
  have ne (k : T.Knob) (hk : k ∈ T.enclosing i) :
      T.branch (k.1.val + 1) i = k.2 ∧ 2 ≤ k.2.card := by
    obtain ⟨s,j⟩ := Finset.mem_filter.mp hk
    obtain ⟨g,l⟩ := (mem_supported k).mp s
    exact ⟨match_branch.mp ((matched l).mpr j),((seam_iff gl).mp g).1.1⟩
  rw [← Finset.card_range (T.terminalDepth A i)]
  refine Finset.card_bij (fun k _ => k.1.val) ?_ ?_ ?_
  · intro k hk
    obtain ⟨g,l⟩ := ne k hk
    apply Finset.mem_range.mpr
    by_contra! u
    have q := T.branch_antitone i (Nat.succ_le_succ u)
    rw [hb,g] at q
    have r := Finset.card_le_card q
    rw [Finset.card_singleton] at r
    omega
  · intro k hk l hl d
    change k.1.val = l.1.val at d
    exact Prod.ext (Fin.ext d) ((ne k hk).1.symm.trans (by rw [d,(ne l hl).1]))
  intro n hn
  have l := Finset.mem_range.mp hn
  let k : Fin T.degree := ⟨n,lt_of_lt_of_le l hD.splitDepth_le⟩
  have sub : D ⊆ T.branch (n+1) i := by
    have w := T.branch_antitone i (show n+1 ≤ T.splitDepth D from l)
    rw [hD.branch_splitDepth hi] at w
    exact w
  have c : 2 ≤ (T.knobAt i k).2.card := le_trans hD.1 (Finset.card_le_card sub)
  exact ⟨T.knobAt i k,Finset.mem_filter.mpr
    ⟨nontrivial_supported gl A (T.knobAt i k) (i := i) rfl c,T.own _ _⟩,rfl⟩

theorem contact_sum (i : J) :
    ∑ C ∈ T.seams, (T.contact C : ℤ) * (if i ∈ C then 1 else 0) = (T.terminalDepth A i : ℤ) := by
  rw [← enclosing_depth gl A i]
  let f : T.Knob → ℤ := fun k => if i ∈ k.2 then 1 else 0
  have e : ((T.enclosing i).card : ℤ) = ∑ k ∈ T.supported, f k := by
    simp [enclosing,Finset.sum_boole,f]
  rw [e,sum_supported]
  refine Finset.sum_congr rfl fun C h => ?_
  dsimp only [f]
  by_cases t : i ∈ C <;> simp [t,card_dates gl h]

end Cluster.ExpansionData

end LeanK6.PeriodMaps.Sphere.Geo
end
