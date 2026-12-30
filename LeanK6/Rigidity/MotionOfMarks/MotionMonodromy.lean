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

public import LeanK6.Rigidity.MotionOfMarks.MotionReading
public import LeanK6.Rigidity.MotionOfMarks.MotionFactor

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6900
set_option synthInstance.maxHeartbeats 180000

namespace LeanK6.PeriodMaps.Sphere.Geo
open Filter Set Metric Topology
open scoped Classical OnePoint BigOperators Topology unitInterval
open LeanK6.PeriodMaps.Atlas PathClasses
open LeanK6.ColoredSpheres.Braid DiskBraids
open ColoredDisk ColoredDisk.FramedLifts
open Rotate Cluster

namespace Cluster.ExpansionData
variable {J : Type} [Fintype J] {z v : J → ℂ → ℂ}
  {T : ExpansionData z} {A : 3 ≤ (Finset.univ.image (fun i => T.coeff i 0)).card}
  {L : Mark.FrameLaurent v} (M : T.StableLimit A L)
  (gl : SphericalChart.StableWitness.Gluing T)

variable (S : T.StableSections) {α : Type*} (w : List α) (e : Fin w.length ≃ J)

theorem StableLimit.disjoint_monodromy :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ {x : Ordered w.length} (q : Path x x),
      S.Traces A w e v r q → ∀ stem : Path (basepoint w) (projectFramed w x),
        ∃ (a : T.Thin r) (f : Frames w.length)
          (s : Path (basepoint w) (projectFramed w (a.orbit e 1,f))),
          a.DisjointProduct w e f s M gl S (atLoop w stem q) := by
  obtain ⟨R,valid⟩ := T.linearHomotopy
  let d := min R M.radius
  have ok : T.Valid d := T.valid_mono valid (lt_min valid.1 M.positive) (min_le_left _ _)
  have h : d ≤ M.radius := min_le_right _ _
  obtain ⟨frames,read⟩ := M.read_frames e h
  filter_upwards [T.eventually_thin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ok.1)] with r a lt
  obtain ⟨p,pos⟩ := centerCircle r d a.pos lt
  intro x q traces stem
  let m := T.framedMark e ok frames
  have eq := StableSections.Traces.eq S A w e v q traces ok frames read p pos
  obtain ⟨b,g⟩ := replace_loop stem (q.map (deck w).cont)
    ((p.map m.continuous).map (deck w).cont) (fun t => congrArg (projectFramed w) (eq t))
  obtain ⟨s,k⟩ := a.reduce w ok e frames p pos b
  refine ⟨a,_,s,a.disjoint_product w e _ s M gl S _ ?_⟩
  have u : atLoop w stem q = atLoop w b (p.map m.continuous) := g
  rw [u,k,M.total_winding e a.pos lt (lt_of_lt_of_le lt h) frames read p pos]

include M gl in
theorem StableLimit.finite_monodromy
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (θ : α → Kˣ) (ρ : DiskBraids.colored w →* Module.End K V)
    (N : ℕ) (n : 0 < N) (ph : ∀ i, θ i ^ N = 1) (kill : ∀ b ∈ turns w, (ρ b)^N = 1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ {x : Ordered w.length} (q : Path x x),
      S.Traces A w e v r q → ∀ stem : Path (basepoint w) (projectFramed w x),
        SNC.TorsionLift (framedAuto w θ ρ) (atLoop w stem q) := by
  filter_upwards [M.disjoint_monodromy gl S w e] with r d
  intro x q h stem
  obtain ⟨a,f,s,p⟩ := d q h stem
  exact p.torsion w a e f s M gl S θ ρ N n ph kill

end Cluster.ExpansionData

end LeanK6.PeriodMaps.Sphere.Geo
end
